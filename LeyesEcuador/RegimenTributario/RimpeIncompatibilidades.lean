import LeyesEcuador.RegimenTributario.RimpeSalida

/-!
# Choques del RIMPE entre la ley, el reglamento, la resolución y el boletín del SRI

Autor: Daniel Sánchez

Compara los Arts. 97.3 a 97.5 de la LRTI con el reglamento de la ley (Arts. 217, 221, 228 y 230),
la Resolución NAC-DGERCGC24-00000027 (R.O.-S. 612, 31-VII-2024) y el boletín 066 del SRI
(29-XII-2026). De esos tres textos se usa la regla en palabras propias, sin cita literal. Las
fuentes están en `docs/fuentes.md` y las lecturas son I-4635 a I-4639.
-/

namespace LeyesEcuador.RegimenTributario

/-! ## A dónde va un negocio popular que vende más de US$ 20.000 -/

inductive RegimenSiguiente where
  | negocioPopular
  | emprendedor
  | general
  deriving DecidableEq, Repr

/-- Art. 3 de la resolución: al cierre del año, quien deja de ser negocio popular sigue como
emprendedor solo por el tiempo que le falte del plazo máximo; si ya lo superó, pasa al régimen
general. `periodos` son los ejercicios que ya cumplió en el régimen (I-4635). -/
def regimenSegunResolucion (periodos ingresos : Nat) : RegimenSiguiente :=
  if ingresos ≤ topeNegocioPopular then .negocioPopular
  else if sigueEnRimpe periodos ingresos false false then .emprendedor
  else .general

/-- Boletín 066: mira solo los ingresos del año y no distingue por el tiempo en el régimen. -/
def regimenSegunBoletin (ingresos : Nat) : RegimenSiguiente :=
  if ingresos ≤ topeNegocioPopular then .negocioPopular
  else if ingresos ≤ topeRimpe then .emprendedor
  else .general

/-- Entre US$ 20.000 y US$ 300.000, el boletín y la resolución coinciden solo si el negocio popular
lleva menos de tres ejercicios en el régimen. -/
theorem boletin_y_resolucion_coinciden_sii (periodos ingresos : Nat) (h : usd 20000 < ingresos)
    (ht : ingresos ≤ usd 300000) :
    regimenSegunBoletin ingresos = regimenSegunResolucion periodos ingresos ↔ periodos < 3 := by
  have h1 : ¬ ingresos ≤ usd 20000 := Nat.not_le.mpr h
  by_cases hp : periodos < 3 <;>
    simp [regimenSegunBoletin, regimenSegunResolucion, sigueEnRimpe, topeNegocioPopular, topeRimpe,
      h1, ht, hp]

/-- Un negocio popular con tres ejercicios cumplidos que pasa de US$ 20.000 va al régimen general. -/
theorem negocio_popular_con_plazo_cumplido_va_al_general (periodos ingresos : Nat)
    (hp : 3 ≤ periodos) (h : usd 20000 < ingresos) :
    regimenSegunResolucion periodos ingresos = .general := by
  have h1 : ¬ ingresos ≤ usd 20000 := Nat.not_le.mpr h
  have h2 : ¬ periodos < 3 := by omega
  simp [regimenSegunResolucion, sigueEnRimpe, topeNegocioPopular, h1, h2]

/-- Con US$ 25.000: quien empezó en 2025 cumplió dos ejercicios y pasa a emprendedor; quien empezó en
2022 cumplió cinco y pasa al general. -/
example : regimenSegunResolucion 2 (usd 25000) = .emprendedor ∧
    regimenSegunResolucion 5 (usd 25000) = .general := by decide

/-! ## Art. 97.3: la categoría depende de sí misma -/

/-- Una categoría es coherente si, al medir los ingresos como la mide esa categoría, el Art. 97.3
devuelve la misma. Solo a los negocios populares se les restan los sueldos (I-4636). -/
def categoriaCoherente (c : CategoriaRimpe) (ventas sueldos : Nat) : Bool :=
  categoriaRimpe true (ingresosBrutosRimpe ventas 0 sueldos (c == .negocioPopular)) == some c

/-- Hallazgo: si las ventas pasan de US$ 20.000 y, sin los sueldos, no pasan, las dos categorías son
coherentes. El Art. 97.3 no dice cuál le toca a la persona. -/
theorem dos_categorias_coherentes (ventas sueldos : Nat) (h : usd 20000 < ventas)
    (ht : ventas ≤ usd 300000) (hs : ventas - sueldos ≤ usd 20000) :
    categoriaCoherente .negocioPopular ventas sueldos = true ∧
      categoriaCoherente .emprendedor ventas sueldos = true := by
  have h1 : ¬ ventas ≤ usd 20000 := Nat.not_le.mpr h
  have h2 : ¬ usd 300000 < ventas := Nat.not_lt.mpr ht
  have h3 : ¬ usd 300000 < ventas - sueldos :=
    Nat.not_lt.mpr (Nat.le_trans (Nat.sub_le ..) ht)
  simp [categoriaCoherente, categoriaRimpe, ingresosBrutosRimpe, topeRimpe, topeNegocioPopular,
    h1, h2, h3, hs]

/-- Con ventas de US$ 28.000 y sueldos de US$ 10.000 valen las dos. -/
example : categoriaCoherente .negocioPopular (usd 28000) (usd 10000) = true ∧
    categoriaCoherente .emprendedor (usd 28000) (usd 10000) = true := by decide

/-! ## Reglamento, Art. 228: la base sin sueldos -/

/-- El reglamento resta devoluciones y descuentos, y no menciona los sueldos (I-4637). -/
def baseSegunReglamento (ingresosGravados descuentosYDevoluciones : Nat) : Nat :=
  ingresosGravados - descuentosYDevoluciones

/-- Un negocio popular al día con el IESS y con sueldos pagados tiene una base mayor con el
reglamento que con la ley. -/
theorem reglamento_da_base_mayor (ingresos descuentos sueldos : Nat) (hs : 0 < sueldos)
    (h : descuentos < ingresos) :
    ingresosBrutosRimpe ingresos descuentos sueldos true <
      baseSegunReglamento ingresos descuentos := by
  simp only [ingresosBrutosRimpe, baseSegunReglamento, ite_true]
  omega

/-! ## Art. 97.4: relación de dependencia -/

/-- Art. 97.4, literal b): la relación de dependencia excluye del régimen aunque la persona ejerza
otras actividades. -/
def excluidoPorDependenciaSegunLey (tieneEmpleo _tieneNegocio : Bool) : Bool := tieneEmpleo

/-- Art. 2, literal d), de la resolución: excluye solo a quien se dedica exclusivamente al trabajo en
relación de dependencia (I-4639). -/
def excluidoPorDependenciaSegunResolucion (tieneEmpleo tieneNegocio : Bool) : Bool :=
  tieneEmpleo && !tieneNegocio

/-- La ley y la resolución difieren en un solo caso: quien tiene empleo y además un negocio. -/
theorem dependencia_difiere_sii (empleo negocio : Bool) :
    excluidoPorDependenciaSegunLey empleo negocio ≠
      excluidoPorDependenciaSegunResolucion empleo negocio ↔ empleo = true ∧ negocio = true := by
  cases empleo <;> cases negocio <;> decide

end LeyesEcuador.RegimenTributario
