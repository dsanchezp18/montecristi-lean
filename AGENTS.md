# AGENTS.md

Guía para agentes que trabajan en este repositorio (Lean 4, sin Mathlib).

## Alcance

- Montecristi.lean empieza por la Constitución y sigue con el resto de leyes. Las dos primeras
  normas son la Constitución de 2008 (`LeyesEcuador/Constitucion/`) y el Código del Trabajo
  (`LeyesEcuador/CodigoTrabajo/`). El 12 de diciembre de 2026 el titular pidió ampliar el trabajo a
  otras leyes. Cada ley nueva tiene su carpeta en `LeyesEcuador/`, su ledger
  `data/cobertura-<norma>.csv` con el formato del Código del Trabajo, una línea en `norms` de
  `scripts/comparar_citas.py` y una entrada en `sitio/normas.json`. Su cobertura se comprueba con
  `python scripts/cobertura_norma.py <norma>`.
- Cada artículo tiene una fila en su ledger, que es la fuente de verdad del avance:
  - Constitución: `data/cobertura-constitucion.csv`, artículos 1 a 444, estado `formalizado`,
    `sin_regla` o `pendiente`.
  - Código del Trabajo: `data/cobertura-codigo-trabajo.csv`, un artículo por fila según el texto
    vigente de Lexis (incluye los numerados con punto, como 47.1, y los innumerados como
    `innumerado-tras-X-n`), estado `formalizado`, `sin_regla`, `derogado` o `pendiente`.
- Un artículo del Código del Trabajo que repite una regla de la Constitución se prueba igual a ella
  (ver Art. 4 contra Art. 326.2 en `Principios.lean`), no se redefine.

## Antes de escribir código

Leer `README.md`, `docs/interpretaciones.md`, `docs/fuentes.md`, `docs/chequeos.md` y dos módulos
existentes (`Asamblea.lean`, `FuncionJudicial.lean`). Copiar su patrón.

## Flujo por lote

1. Leer el texto vigente de Lexis (`data/raw/comparacion/constitucion-lexis-2024.pdf` o
   `codigo-trabajo-lexis-2026.pdf`, con `pdftotext -enc UTF-8`), quitar el pie de página y los saltos
   de página (`\f`). Las notas de Lexis ("Nota:",
   "CONCORDANCIAS:", "JURISPRUDENCIA:") no son ley. El texto original está en
   `data/texto/constitucion-2008.txt` y `data/texto/codigo-trabajo.txt` (codificación de 2005).
2. Si Lexis marca una reforma, agregar la edición a `data/ediciones.csv`, correr
   `python scripts/descargar_registro_oficial.py` y confirmar la cita en esa edición.
3. Escribir o extender un módulo en `LeyesEcuador/Constitucion/` o `LeyesEcuador/CodigoTrabajo/` y
   registrarlo en `LeyesEcuador.lean`.
4. Verificar:
   - `lake build` (debe pasar)
   - `python scripts/comparar_citas.py` (todas las citas en el texto vigente, 0 fuera de su artículo)
   - `python scripts/cobertura_constitucion.py`
   - `ruff format scripts && ruff check scripts`
5. Actualizar el ledger, el árbol y la cobertura del README, y el conteo de citas en `docs/chequeos.md`.
6. Commit en español, un lote por commit, `git push origin main`, y confirmar CI con `gh run watch`.

## Reglas de Lean

- Probar con `decide`, `omega`, `simp`, `rfl`. Nunca `sorry`, `axiom` ni `native_decide`.
- `omega` no ve a través de abreviaturas como `Centavos`: usar campos `Nat` simples.
- Con `Bool` y `decide`, añadir `decide_eq_true_eq` al `simp only` antes de `omega`.
- Si `decide` alcanza el límite de recursión, `set_option maxRecDepth 4000` antes del docstring.
- Reutilizar los helpers compartidos (`alMenos`, `mayoriaAbsoluta` en `Asamblea.lean`;
  `respaldoMinimo` en `Participacion.lean`) en vez de redefinirlos.

## Reglas de citas

- Cada comentario que cita un artículo debe nombrarlo ("Art. 147, numeral 7: ...").
  Si no lo nombra, el script usa el encabezado del archivo.
- Las citas van palabra por palabra del texto vigente. No usar "..." dentro de una cita: partirla
  en citas separadas. Los corchetes tampoco pasan la comparación.
- No commitear ni citar en extenso `data/raw/` (licenciado sin redistribución).

## Interpretaciones

- Cualquier lectura que el texto no fija va en `docs/interpretaciones.md` como el siguiente `I-xx`,
  con estado `Abierta`. No marcar ninguna como decidida sin que el titular lo pida. El 10 de
  diciembre de 2026 pidió decidir las I-03 a I-60, y el 14 de diciembre de 2026 todas las que seguían
  abiertas; el 24 de diciembre, las catorce nuevas, y el 25, las dieciocho que abrió la revisión y las dieciséis de la revisión de vigencia, y después las 433 que abrieron la LOPDP y las dieciséis leyes nuevas; el 26, las 23 de la segunda revisión del código; el 30, las once de la LOTAIP. Cada decisión lleva su fundamento.
- Mantener las filas ordenadas por número.

## Scripts de Python

- Seguir el encabezado y las secciones de `scripts/comparar_citas.py` (0. Setup a 4. Write outputs).
- Usar `logging`, no `print`. No agregar `assert` sin pedirlo.

## Documentación

- Prosa corta y factual en `docs/`. El titular reescribe el tono.
