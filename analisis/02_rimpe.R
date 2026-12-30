# ============================================================
# Quién sale del RIMPE en enero de 2027 y cuánto cambia su impuesto
# Author: Daniel Sanchez
# Purpose: Contar en el catastro del RUC las sociedades que cumplen tres
#   ejercicios en el RIMPE, comprobar si las cohortes anteriores salieron
#   cuando decía la regla y comparar el impuesto dentro y fuera del régimen
#   con los balances de 2025. Todas las sociedades del RIMPE son
#   emprendedoras; el catastro no separa a los negocios populares, así que
#   las personas naturales no se pueden contar por plazo.
# Inputs:  data/raw/ruc/SRI_RUC_*.csv (SRI, corte de diciembre de 2026) y
#   data/raw/supercias/ranking_2025.csv (Supercías, balances de 2025, con el
#   RUC de cada compañía)
# Outputs: analisis/resultados/rimpe_cohortes.csv y rimpe_impuesto.csv
# ============================================================

# 0. Setup ----

library(DBI)
library(duckdb)
library(dplyr)
library(readr)

cohorte_sale <- 2024
tarifa_pequena <- 0.22

# Los trabajadores reciben 15 % de la utilidad antes del impuesto

participacion <- 0.15

dir.create("analisis/resultados", showWarnings = FALSE)

# 1. Read inputs ----

# El catastro tiene una fila por establecimiento; se deja una por RUC

con <- dbConnect(duckdb())
invisible(dbExecute(con, "SET memory_limit = '4GB'"))

contribuyentes <- dbGetQuery(con, "
  SELECT NUMERO_RUC AS ruc,
    any_value(TIPO_CONTRIBUYENTE) AS tipo,
    any_value(CLASE_CONTRIBUYENTE) AS clase,
    year(try_cast(any_value(FECHA_INICIO_ACTIVIDADES) AS TIMESTAMP)) AS inicio
  FROM read_csv('data/raw/ruc/*.csv', delim = '|', header = true,
                all_varchar = true, quote = '', union_by_name = true,
                ignore_errors = true)
  WHERE ESTADO_CONTRIBUYENTE = 'ACTIVO'
  GROUP BY 1")
dbDisconnect(con, shutdown = TRUE)

balances <- read_csv(
  "data/raw/supercias/ranking_2025.csv",
  col_types = cols(ruc = col_character())
)

# 2. Count companies by start year ----

rimpe_cohortes <- contribuyentes |>
  filter(inicio >= 2018, tipo == "SOCIEDAD") |>
  summarise(
    activas = n(),
    en_rimpe = sum(clase == "RMP", na.rm = TRUE),
    .by = inicio
  ) |>
  mutate(parte = 100 * en_rimpe / activas) |>
  arrange(inicio)

# 3. Compare the tax inside and outside ----

# Compañías que salen, con ventas de 2025 dentro del régimen. Se dejan fuera
# las que declaran una utilidad mayor que sus ventas.

salen <- contribuyentes |>
  filter(tipo == "SOCIEDAD", clase == "RMP", inicio == cohorte_sale) |>
  inner_join(balances, by = join_by(ruc)) |>
  filter(
    ingresos_ventas > 0, ingresos_ventas <= 300000,
    utilidad_ejercicio <= ingresos_ventas
  ) |>
  mutate(
    ventas = ingresos_ventas,
    dentro = case_when(
      ventas <= 2500 ~ 0,
      ventas <= 5000 ~ 5,
      ventas <= 10000 ~ 15,
      ventas <= 15000 ~ 35,
      ventas <= 20000 ~ 60,
      ventas <= 50000 ~ 60 + (ventas - 20000) * 0.01,
      ventas <= 75000 ~ 360 + (ventas - 50000) * 0.0125,
      ventas <= 100000 ~ 672.50 + (ventas - 75000) * 0.015,
      ventas <= 200000 ~ 1047.50 + (ventas - 100000) * 0.0175,
      .default = 2797.52 + (ventas - 200000) * 0.02
    ),
    base = pmax(utilidad_ejercicio, 0) *
      if_else(n_empleados > 0, 1 - participacion, 1),
    fuera = tarifa_pequena * base,
    tramo = case_when(
      ventas <= 20000 ~ "1. Hasta 20.000",
      ventas <= 100000 ~ "2. De 20.001 a 100.000",
      .default = "3. De 100.001 a 300.000"
    )
  )

rimpe_impuesto <- salen |>
  bind_rows(mutate(salen, tramo = "Todas")) |>
  summarise(
    companias = n(),
    sin_utilidad = 100 * mean(utilidad_ejercicio <= 0, na.rm = TRUE),
    paga_menos = 100 * mean(fuera < dentro, na.rm = TRUE),
    paga_mas = 100 * mean(fuera > dentro, na.rm = TRUE),
    mediana_dentro = median(dentro, na.rm = TRUE),
    mediana_fuera = median(fuera, na.rm = TRUE),
    total_dentro = sum(dentro, na.rm = TRUE),
    total_fuera = sum(fuera, na.rm = TRUE),
    .by = tramo
  ) |>
  arrange(tramo)

# 4. Write outputs ----

write_csv(rimpe_cohortes, "analisis/resultados/rimpe_cohortes.csv")
write_csv(rimpe_impuesto, "analisis/resultados/rimpe_impuesto.csv")
