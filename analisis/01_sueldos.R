# ============================================================
# Efecto del salario básico de 500 y del aporte sobre los décimos
# Author: Daniel Sanchez
# Purpose: Medir con los sueldos registrados en el IESS a quién alcanza el
#   salario básico de 500, cuánto cuesta el aporte sobre los décimos y cómo
#   queda el ingreso neto de cada plaza con los dos cambios juntos.
#   Es una cuenta estática: nadie pierde el empleo ni cambia de sueldo por
#   otra razón. Cuenta plazas de asalariados, no personas.
# Inputs:  data/raw/reess/BDD_REESS_2025_12.csv, BDD_REESS_2026_1.csv y
#   BDD_REESS_2026_10.csv (INEC, Registro Estadístico de Empleo en la
#   Seguridad Social)
# Outputs: analisis/resultados/sbu_escenarios.csv, sbu_actividad.csv,
#   sbu_contraste.csv, decimos_aporte.csv, decimos_tramos.csv y
#   neto_tramos.csv
# ============================================================

# 0. Setup ----

library(DBI)
library(duckdb)
library(dplyr)
library(readr)
library(tibble)

basico_2026 <- 482
basico_2027 <- 500

# El total es 20,60 % en los dos sectores; cambia cuánto pone cada uno

tasa_personal_privado <- 0.0945
tasa_personal_publico <- 0.1145
tasa_total <- 0.206
tasa_patronal_privado <- tasa_total - tasa_personal_privado

# Depósito mensual del fondo de reserva: Ley de Seguridad Social, Art. 280

tasa_fondo_reserva <- 0.0833

dir.create("analisis/resultados", showWarnings = FALSE)

# 1. Read inputs ----

# agrupa = 3 son los asalariados. plazas_total es el sector: 1 privado,
# 2 público, 3 trabajo del hogar.

con <- dbConnect(duckdb())
invisible(dbExecute(con, "SET memory_limit = '4GB'"))

sueldos <- dbGetQuery(con, "
  SELECT ano || '-' || lpad(mes, 2, '0') AS periodo,
    CAST(plazas_total AS INT) AS sector, ciiu4_1 AS actividad,
    TRY_CAST(dias AS DOUBLE) AS dias,
    round(TRY_CAST(sueldo AS DOUBLE), 2) AS sueldo,
    count(*)::DOUBLE AS plazas
  FROM read_csv(['data/raw/reess/BDD_REESS_2025_12.csv',
                 'data/raw/reess/BDD_REESS_2026_1.csv',
                 'data/raw/reess/BDD_REESS_2026_10.csv'],
                header = true, all_varchar = true, union_by_name = true)
  WHERE plazas_total IN ('1', '2', '3') AND TRY_CAST(agrupa AS INT) = 3
    AND TRY_CAST(dias AS DOUBLE) > 0
  GROUP BY ALL")
dbDisconnect(con, shutdown = TRUE)

# 2. Prepare data ----

# mensual es el sueldo llevado a 30 días; jornadas son las plazas
# equivalentes a un mes completo

sueldos <- sueldos |>
  mutate(
    mensual = sueldo / dias * 30,
    jornadas = plazas * dias / 30,
    sector = case_when(
      sector == 1 ~ "Privado",
      sector == 2 ~ "Público",
      .default = "Hogar"
    ),
    tasa_personal = if_else(
      sector == "Público", tasa_personal_publico, tasa_personal_privado
    )
  )

octubre <- sueldos |> filter(periodo == "2026-10")

# 3. Estimate the minimum wage increase ----

# Todo sueldo menor al básico sube hasta el básico

sbu_escenarios <- tibble(basico = c(490, 500, 520, 550)) |>
  cross_join(octubre) |>
  mutate(alza = pmax(basico - mensual, 0)) |>
  summarise(
    plazas_total = sum(plazas, na.rm = TRUE),
    plazas_suben = sum(plazas[mensual < basico - 0.005], na.rm = TRUE),
    sueldos = 12 * sum(jornadas * alza, na.rm = TRUE) / 1e6,
    decimo_tercero = sum(jornadas * alza, na.rm = TRUE) / 1e6,
    decimo_cuarto = sum(jornadas, na.rm = TRUE) *
      (first(basico) - basico_2026) / 1e6,
    aporte_patronal = tasa_patronal_privado * sueldos,
    masa = 12 * sum(plazas * sueldo, na.rm = TRUE) / 1e6,
    .by = c(basico, sector)
  ) |>
  mutate(
    parte_plazas = 100 * plazas_suben / plazas_total,
    costo = sueldos + decimo_tercero + decimo_cuarto + aporte_patronal,
    parte_masa = 100 * costo / masa
  )

sbu_actividad <- octubre |>
  filter(sector == "Privado") |>
  mutate(alza = pmax(basico_2027 - mensual, 0)) |>
  summarise(
    plazas_total = sum(plazas, na.rm = TRUE),
    plazas_suben = sum(plazas[mensual < basico_2027 - 0.005], na.rm = TRUE),
    costo = (
      sum(jornadas * alza, na.rm = TRUE) * (13 + 12 * tasa_patronal_privado) +
        sum(jornadas, na.rm = TRUE) * (basico_2027 - basico_2026)
    ) / 1e6,
    masa = 12 * sum(plazas * sueldo, na.rm = TRUE) / 1e6,
    .by = actividad
  ) |>
  mutate(
    parte_plazas = 100 * plazas_suben / plazas_total,
    parte_masa = 100 * costo / masa
  ) |>
  arrange(desc(plazas_suben))

# Contraste: la misma regla sobre diciembre de 2025, contra lo que pasó en
# enero de 2026, cuando el básico subió de 470 a 482

sbu_contraste <- sueldos |>
  filter(sector == "Privado", periodo %in% c("2025-12", "2026-01")) |>
  mutate(
    tope = pmin(mensual, 800),
    tope_regla = pmin(pmax(mensual, basico_2026), 800)
  ) |>
  summarise(
    parte_en_basico = 100 *
      sum(plazas[mensual <= basico_2026 + 0.5], na.rm = TRUE) /
      sum(plazas, na.rm = TRUE),
    sueldo_medio = sum(plazas * tope, na.rm = TRUE) / sum(plazas, na.rm = TRUE),
    sueldo_medio_regla = sum(plazas * tope_regla, na.rm = TRUE) /
      sum(plazas, na.rm = TRUE),
    .by = periodo
  )

# 4. Estimate the contribution on the thirteenth and fourteenth salaries ----

# En un año completo el décimo tercero es un sueldo mensual y el décimo
# cuarto un salario básico, según los días trabajados

decimos <- octubre |>
  mutate(
    mensual_2027 = pmax(mensual, basico_2027),
    base = mensual_2027 + basico_2027,
    aporte_personal = base * tasa_personal,
    neto_2026 = mensual * 12 * (1 - tasa_personal) + mensual + basico_2026,
    neto_2027 = mensual_2027 * 12 * (1 - tasa_personal) +
      base * (1 - tasa_personal),
    cambio_neto = neto_2027 - neto_2026,
    tramo = case_when(
      mensual < basico_2027 - 0.005 ~ "1. Menos de 500",
      mensual <= 600 ~ "2. De 500 a 600",
      mensual <= 800 ~ "3. De 601 a 800",
      mensual <= 1200 ~ "4. De 801 a 1.200",
      mensual <= 2000 ~ "5. De 1.201 a 2.000",
      .default = "6. Más de 2.000"
    )
  )

decimos_aporte <- decimos |>
  summarise(
    plazas = sum(plazas, na.rm = TRUE),
    base = sum(jornadas * base, na.rm = TRUE) / 1e6,
    personal = sum(jornadas * aporte_personal, na.rm = TRUE) / 1e6,
    total = tasa_total * base,
    patronal = total - personal,
    fondo_reserva = tasa_fondo_reserva * base,
    .by = sector
  )

decimos_tramos <- decimos |>
  summarise(
    plazas = sum(plazas, na.rm = TRUE),
    aporte_medio = sum(jornadas * aporte_personal, na.rm = TRUE) /
      sum(jornadas, na.rm = TRUE),
    .by = tramo
  ) |>
  arrange(tramo)

# Los dos cambios juntos, en el sector privado y con el año completo

neto_tramos <- decimos |>
  filter(sector == "Privado") |>
  summarise(
    plazas = sum(plazas, na.rm = TRUE),
    pierden = sum(plazas[cambio_neto < 0], na.rm = TRUE),
    cambio_medio = sum(jornadas * cambio_neto, na.rm = TRUE) /
      sum(jornadas, na.rm = TRUE),
    cambio_pct = 100 * sum(jornadas * cambio_neto, na.rm = TRUE) /
      sum(jornadas * neto_2026, na.rm = TRUE),
    .by = tramo
  ) |>
  mutate(parte_pierden = 100 * pierden / plazas) |>
  arrange(tramo)

# 5. Write outputs ----

write_csv(sbu_escenarios, "analisis/resultados/sbu_escenarios.csv")
write_csv(sbu_actividad, "analisis/resultados/sbu_actividad.csv")
write_csv(sbu_contraste, "analisis/resultados/sbu_contraste.csv")
write_csv(decimos_aporte, "analisis/resultados/decimos_aporte.csv")
write_csv(decimos_tramos, "analisis/resultados/decimos_tramos.csv")
write_csv(neto_tramos, "analisis/resultados/neto_tramos.csv")
