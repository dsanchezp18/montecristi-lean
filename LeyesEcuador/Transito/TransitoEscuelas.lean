import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Transito.TransitoSanciones

/-!
# Escuelas de conducción (LOTTTSV, Arts. 188, 188A, 193 y 194)

Autor: Daniel Sánchez

Cuánta práctica lleva un curso, qué pasa con las faltas que se corrigen a tiempo y cuándo una escuela
pierde la autorización. El Art. 188A y parte de los Arts. 193 y 194 son de la reforma del R.O.-7S. 380,
30-IX-2026.
-/

namespace LeyesEcuador.Transito

open COGEP (Calendario enTermino enPlazo)

/-! ## Art. 188A: horas de práctica -/

/-- Art. 188A: la práctica debe ser "un mínimo del veinticinco por ciento (25%) y un máximo del cuarenta
por ciento (40%) del contenido total de la malla curricular."

Art. 188A: "Para los cursos de obtención de licencia de conducción profesional, la formación práctica
deberá representar al menos el cuarenta por ciento (40%) del total de la malla curricular."

La primera regla habla de todos los cursos y no exceptúa a los profesionales, así que en ellos se suman
las dos (I-2217). Horas de práctica y horas totales. -/
def practicaValida (profesional : Bool) (practica total : Nat) : Bool :=
  decide (total * 25 ≤ practica * 100) && decide (practica * 100 ≤ total * 40) &&
    (!profesional || decide (total * 40 ≤ practica * 100))

/-- Leídas juntas, las dos reglas dejan al curso profesional un solo valor: exactamente el 40 %. -/
theorem profesional_exactamente_cuarenta (p t : Nat) :
    practicaValida true p t = true ↔ p * 100 = t * 40 := by
  simp only [practicaValida, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
  omega

/-- Si el total de horas no es múltiplo de cinco, ningún número entero de horas de práctica cumple. -/
theorem malla_multiplo_de_cinco (p t : Nat) (h : practicaValida true p t = true) : t % 5 = 0 := by
  rw [profesional_exactamente_cuarenta] at h
  omega

example : practicaValida true 192 480 = true ∧ practicaValida true 193 480 = false ∧
    practicaValida false 10 40 = true ∧ practicaValida false 9 40 = false := by decide

/-- Art. 188: "La capacitación práctica será de forma presencial." La teórica puede ser virtual si se
cumplen los requisitos del Directorio. -/
def modalidadAdmitida (esPractica esVirtual cumpleRequisitosDelDirectorio : Bool) : Bool :=
  !esVirtual || (!esPractica && cumpleRequisitosDelDirectorio)

/-- Art. 188: las escuelas realizan "obligatoriamente, al menos dos veces al año, actividades y programas
gratuitos de educación y seguridad vial". No hacerlos es falta leve (Art. 194, literal a, número 3). -/
def programasGratuitosCumplidos (veces : Nat) : Bool := decide (2 ≤ veces)

/-! ## Arts. 193 y 194: faltas -/

/-- Art. 193: ante una posible falta leve se dispone que la escuela "subsane los incumplimientos en un
término máximo de treinta (30) días." El procedimiento sancionador empieza "De persistir el
incumplimiento": si la escuela subsanó, se mira el día en que lo hizo, y si no, se espera a que venza el
término. `hoy` es el día en que se decide. -/
def iniciaProcedimientoPorLeve (cal : Calendario) (disposicion hoy : Nat) (subsanacion : Option Nat) : Bool :=
  match subsanacion with
  | none => decide (disposicion < hoy) && !enTermino cal 30 disposicion hoy
  | some dia => decide (disposicion < dia) && !enTermino cal 30 disposicion dia

/-- Subsanar dentro de treinta días de calendario siempre evita el procedimiento. -/
theorem subsanar_en_treinta_dias_basta (cal : Calendario) (d hoy s : Nat) (h : enPlazo 30 d s = true) :
    iniciaProcedimientoPorLeve cal d hoy (some s) = false := by
  simp [iniciaProcedimientoPorLeve, COGEP.plazo_dentro_de_termino cal h]

/-- Sin subsanar, el procedimiento no empieza el primer día ni el último del término, sino al siguiente.
Subsanar el mismo día de la disposición lo evita. -/
example : iniciaProcedimientoPorLeve (fun _ => true) 10 10 none = false ∧
    iniciaProcedimientoPorLeve (fun _ => true) 10 40 none = false ∧
    iniciaProcedimientoPorLeve (fun _ => true) 10 41 none = true ∧
    iniciaProcedimientoPorLeve (fun _ => true) 10 50 (some 10) = false ∧
    iniciaProcedimientoPorLeve (fun _ => true) 10 50 (some 41) = true := by decide

/-- Art. 194, literal a, número 1: es leve no atender un requerimiento "dentro de los quince días
posteriores a su recepción". Días de calendario: el texto no dice término (I-2218). -/
def requerimientoAtendido (recepcion respuesta : Nat) : Bool := enPlazo 15 recepcion respuesta

/-- Responder el mismo día de la recepción también vale. -/
example : requerimientoAtendido 10 10 = true ∧ requerimientoAtendido 10 25 = true ∧
    requerimientoAtendido 10 26 = false := by decide

/-- Art. 193: la medida provisional es "la suspensión de hasta 15 días de la escuela", cuando el interés
público esté seriamente comprometido o haya "dos o más infracciones" a la vez. -/
def suspensionProvisionalValida (interesPublicoComprometido : Bool) (infracciones dias : Nat) : Bool :=
  (interesPublicoComprometido || decide (2 ≤ infracciones)) && decide (dias ≤ 15)

/-- Gravedad de una nueva falta leve según las sanciones leves ya recibidas en el mismo año.

Art. 194, literal b, número 11: es grave "Haber sido sancionada la escuela por dos ocasiones con faltas
leves dentro del mismo año". La segunda leve ya se sanciona como grave por reincidencia, así que el número
11 no añade nada para la escuela que reincide (I-2219). -/
def gravedadDeLaLeve (sancionesLevesEnElAnio : Nat) : Gravedad :=
  if sancionesLevesEnElAnio = 0 then .leve else .grave

/-- Art. 194: "En caso de reincidencia por la cual haya sido sancionado con falta muy grave por dos
ocasiones dentro del periodo de cinco años, se procederá a aplicar la revocatoria de la autorización".
Años entre las dos sanciones, en días (I-02). La reforma alargó el período, que era el mismo año. -/
def escuelaPierdeLaAutorizacion (sancionesMuyGraves diasEntrePrimeraYSegunda : Nat) : Bool :=
  decide (2 ≤ sancionesMuyGraves) && decide (diasEntrePrimeraYSegunda ≤ 5 * 365)

/-- Art. 194: "El cobro de la sanción pecuniaria no excluye la sanción de revocatoria." La segunda muy
grave cuesta la multa y la autorización. -/
theorem segunda_muy_grave_multa_y_revocatoria (sbu dias : Nat) (h : dias ≤ 1825) (hs : 0 < sbu) :
    escuelaPierdeLaAutorizacion 2 dias = true ∧ 0 < multa .escuelaDeConduccion .muyGrave sbu := by
  refine ⟨?_, ?_⟩
  · have : dias ≤ 5 * 365 := h
    simp [escuelaPierdeLaAutorizacion]; omega
  · show 0 < 20 * sbu
    omega

/-- Art. 194, literal c, número 18: el archivo de los alumnos se guarda "por al menos 5 años", lo mismo que
dura la licencia. Perder el archivo antes es falta muy grave. -/
def archivoConservado (aniosGuardado : Nat) : Bool := decide (5 ≤ aniosGuardado)

/-- Los cinco años del archivo son los mismos de la potestad para sancionar una falta muy grave
(Art. 85A). -/
theorem archivo_dura_lo_que_la_potestad (a : Nat) :
    archivoConservado a = decide (aniosDePrescripcion .muyGrave ≤ a) := rfl

end LeyesEcuador.Transito
