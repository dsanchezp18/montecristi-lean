import LeyesEcuador.IdentidadCivil.IdentidadNacimiento

/-!
# Inscripción de la defunción (LOGIDC, Arts. 64, 66, 67, 68, 70 y 72)

Autor: Daniel Sánchez

En cuánto tiempo se inscribe una muerte, quién la declara y con qué documento.

La ley da dos medidas que no calzan: el Art. 19 deja tres días para notificar la defunción y
el Art. 68 deja 48 horas para inscribirla. Las horas se cuentan completas; el Art. 68 no dice
qué pasa con las fracciones, y aquí una inscripción a las 48 horas exactas está a tiempo.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil LOSEP

/-! ## Art. 68: plazo -/

/-- Momentos medidos en horas desde un mismo origen. -/
structure Defuncion where
  horaDeLaMuerte : Nat
  /-- Cuándo se tuvo conocimiento; `none` si se supo en el acto. -/
  horaDelConocimiento : Option Nat := none
  deriving Repr

/-- Art. 68: el plazo es "de 48 horas contadas desde el momento de su fallecimiento o desde que se tuvo
conocimiento del hecho." Si se supo después, corre desde que se supo (I-3214). -/
def Defuncion.inicioDelPlazo (d : Defuncion) : Nat :=
  max d.horaDeLaMuerte (d.horaDelConocimiento.getD d.horaDeLaMuerte)

def defuncionATiempo (d : Defuncion) (horaDeLaInscripcion : Nat) : Bool :=
  decide (horaDeLaInscripcion ≤ d.inicioDelPlazo + 48)

/-- Enterarse tarde nunca acorta el plazo. -/
theorem conocimiento_tardio_no_acorta (m c i : Nat)
    (h : defuncionATiempo ⟨m, none⟩ i = true) : defuncionATiempo ⟨m, some c⟩ i = true := by
  simp only [defuncionATiempo, decide_eq_true_eq] at h ⊢
  simp only [Defuncion.inicioDelPlazo, Option.getD] at h ⊢
  omega

example : defuncionATiempo ⟨10, none⟩ 58 = true ∧ defuncionATiempo ⟨10, none⟩ 59 = false ∧
    defuncionATiempo ⟨10, some 100⟩ 148 = true := by decide

/-- El tercer día del Art. 19 llega tarde para el Art. 68: quien notifica a las 72 horas de una muerte
conocida en el acto cumple el plazo para notificar, y la inscripción ya es extraordinaria. -/
theorem notificar_al_tercer_dia_llega_tarde (m : Nat) :
    notificacionATiempo .defuncion 3 = true ∧ defuncionATiempo ⟨m, none⟩ (m + 24 * 3) = false := by
  refine ⟨by decide, ?_⟩
  simp only [defuncionATiempo, decide_eq_false_iff_not]
  simp only [Defuncion.inicioDelPlazo, Option.getD]
  omega

/-- Hasta las 48 horas exactas, la inscripción está a tiempo. -/
theorem dentro_de_48_horas_alcanza (m h : Nat) (hh : h ≤ 48) :
    defuncionATiempo ⟨m, none⟩ (m + h) = true := by
  simp only [defuncionATiempo, decide_eq_true_eq]
  simp only [Defuncion.inicioDelPlazo, Option.getD]
  omega

/-- El segundo día de calendario puede pasar ya de las 48 horas: una muerte a la 1:00 del día 0,
notificada a las 23:00 del día 2, cumple el Art. 19 y llega tarde para el Art. 68. -/
example : notificacionATiempo .defuncion 2 = true ∧ defuncionATiempo ⟨1, none⟩ (24 * 2 + 23) = false := by
  decide

/-! ## Art. 66: documento base -/

/-- Quién llena y firma el formulario de defunción. -/
structure FormularioDeDefuncion where
  firmaDeMedico : Bool := false
  /-- No existen médicos en el lugar o las circunstancias no lo permiten. -/
  sinMedicosDisponibles : Bool := false
  testigos : Nat := 0
  deriving Repr

/-- Art. 66: firma el médico que certifique la defunción, el médico legista o "cualquier otro médico que
haya verificado el fallecimiento". "Donde no existan médicos o las circunstancias no lo permitan, el
formulario de defunción se llenará con la declaración de dos testigos que conocieron el hecho." -/
def pruebaLaDefuncion (f : FormularioDeDefuncion) : Bool :=
  f.firmaDeMedico || (f.sinMedicosDisponibles && decide (2 ≤ f.testigos))

/-- Los testigos valen solo donde falta el médico. -/
theorem testigos_solo_sin_medico (n : Nat) :
    pruebaLaDefuncion { testigos := n } = false := by
  simp [pruebaLaDefuncion]

example : pruebaLaDefuncion { sinMedicosDisponibles := true, testigos := 2 } = true ∧
    pruebaLaDefuncion { sinMedicosDisponibles := true, testigos := 1 } = false := by decide

/-! ## Art. 67: quién declara -/

/-- Quien declara la muerte. -/
inductive Declarante where
  | pareja
  | hijo (edad : Nat)
  | progenitor
  /-- Pariente que no es hijo ni progenitor. -/
  | pariente (vinculo : Vinculo) (edad : Nat)
  /-- Director de un establecimiento de salud, de asistencia social o penitenciario, jefe militar o
  policial, capitán de nave o conductor de transporte. -/
  | autoridadDelLugar
  /-- Persona sin parentesco que conoció el hecho. -/
  | tercero
  deriving Repr, DecidableEq

/-- Art. 67: declaran, en su orden, "El o la cónyuge o conviviente sobreviviente", "Los hijos o hijas
mayores de 18 años", el padre o la madre, "Los parientes hasta el cuarto grado de consanguinidad y
segundo de afinidad" y "Los demás parientes mayores de 18 años". El numeral 4 no pide edad y el 5
sí. Un hijo menor de dieciocho no entra en el numeral 2, pero es pariente en primer grado y entra en el
4 (I-3215, I-3230). -/
def ordenDelDeclarante : Declarante → Option Nat
  | .pareja => some 1
  | .hijo e => if esMayorDeEdad e then some 2 else some 4
  | .progenitor => some 3
  | .pariente v e =>
    if parienteHasta 4 2 v then some 4
    else if (v matches .consanguinidad _ | .afinidad _) && esMayorDeEdad e then some 5
    else none
  | .autoridadDelLugar | .tercero => none

/-- Art. 67: "A falta de las personas citadas en los numerales anteriores de este artículo, podrán
declarar los directores, directoras o representantes de establecimientos de salud", jefes militares o
policiales, capitanes y conductores. Las "personas sin vínculo de parentesco para con el fallecido que
hayan conocido el hecho" declaran según el Reglamento. -/
def puedeDeclarar (d : Declarante) (hayObligados cumpleElReglamento : Bool) : Bool :=
  match d with
  | .autoridadDelLugar => !hayObligados
  | .tercero => cumpleElReglamento
  | _ => (ordenDelDeclarante d).isSome

/-- Una sobrina de diecisiete años puede declarar la muerte de su tío, y una hija de diecisiete la de
su madre: las dos por el numeral 4. A los dieciocho, la hija pasa al numeral 2. -/
theorem hija_y_sobrina_declaran :
    ordenDelDeclarante (.pariente (.consanguinidad 3) 17) = some 4 ∧
      ordenDelDeclarante (.hijo 17) = some 4 ∧ ordenDelDeclarante (.hijo 18) = some 2 := by decide

/-- Para inscribir un nacimiento, en cambio, el Art. 32 pide dieciocho años a esos mismos parientes. -/
theorem nacimiento_pide_edad_a_todos (v : Vinculo) (e : Nat) (h : Bool)
    (hp : ordenDelObligado (.pariente v e h) = some 2) :
    esMayorDeEdad e = true ∧ ordenDelDeclarante (.pariente v e) = some 4 := by
  simp only [ordenDelObligado] at hp
  split at hp
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.2, by simp [ordenDelDeclarante, hc.1.1]⟩
  · simp at hp

example : ordenDelDeclarante (.pariente (.consanguinidad 5) 18) = some 5 ∧
    ordenDelDeclarante (.pariente (.consanguinidad 5) 17) = none ∧
    ordenDelDeclarante (.pariente .ninguno 40) = none := by decide

/-! ## Arts. 64, 70 y 72: inhumación, muerte presunta y defunción fetal -/

/-- Art. 64: el cadáver se puede inhumar, cremar o sepultar "una vez que se constate por cualquier medio
que el Registro de Estadísticas Vitales fue notificado". Basta la notificación: no hace falta que la
defunción ya esté inscrita.

Art. 72: en la defunción fetal es al revés: la autoridad "inscribirá la defunción con base en el
informe estadístico físico o electrónico" y, "Cumplido el requisito precedente, extenderá la
correspondiente autorización para la inhumación, cremación o sepultura." -/
def puedeInhumarse (esFetal notificado inscrita : Bool) : Bool :=
  if esFetal then inscrita else notificado

example : puedeInhumarse false true false = true ∧ puedeInhumarse true true false = false := by
  decide

/-- Art. 70: para inscribir una muerte presunta "será necesaria la correspondiente sentencia debidamente
ejecutoriada." -/
def muertePresuntaInscribible (sentencia ejecutoriada : Bool) : Bool := sentencia && ejecutoriada

/-- Sin peligro de por medio, entre las últimas noticias y la inscripción de la muerte presunta pasan al
menos dos años: es lo que el Código Civil pide para la sentencia. -/
theorem muerte_presunta_tarda_dos_anios (meses mesesDesdeCitacion : Nat)
    (h : muertePresuntaInscribible (puedeDeclararseLaMuerte meses mesesDesdeCitacion false) true
      = true) : 24 ≤ meses := by
  simp only [muertePresuntaInscribible, puedeDeclararseLaMuerte, Bool.and_true, Bool.false_and,
    Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end LeyesEcuador.IdentidadCivil
