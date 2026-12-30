# Análisis de las proyecciones

Los scripts estiman con datos lo que muestran las entradas de `sitio/entradas/`. Se corren desde la raíz del repo. Los datos van en `data/raw/`, que git ignora: aquí solo se guardan resultados agregados.

| Script | Qué estima | Datos |
|---|---|---|
| `01_sueldos.R` | Alza del salario básico a 500 dólares, aporte sobre los décimos y los dos cambios juntos | REESS del INEC, `data/raw/reess/BDD_REESS_*.csv` |
| `02_rimpe.R` | Sociedades que salen del RIMPE en 2027 y su impuesto dentro y fuera | Catastro del RUC del SRI por provincia, `data/raw/ruc/`, y balances de 2025 de Supercías, `data/raw/supercias/ranking_2025.csv` |

`ranking_2025.csv` une el ranking de Supercías con el RUC de cada compañía por su número de expediente. Tiene las columnas `ruc`, `ingresos_ventas`, `utilidad_ejercicio`, `utilidad_an_imp`, `impuesto_renta`, `n_empleados` y `ciiu_n1`.
