import LeyesEcuador.CodigoCivil.CivilPreliminar
import LeyesEcuador.CodigoCivil.Personas
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Inscripción del nacimiento (LOGIDC, Arts. 19, 25, 26, 27, 28, 31, 32, 42 y 43)

Autor: Daniel Sánchez

Los plazos para notificar e inscribir un nacimiento, cuándo la inscripción es
extraordinaria, quién la pide y con qué prueba.

La Ley Reformatoria (R.O.-S. 517, 13-III-2024) redujo el plazo ordinario a tres
días para los partos en centros de salud y dejó el inciso que llama
extraordinarias a las inscripciones "Pasados los noventa días". Lean prueba que
entre el cuarto y el nonagésimo día el Art. 31 no da nombre a la inscripción; el
modelo aplica ahí el Art. 25 (I-3201).

Los días se cuentan desde el nacimiento, sin contar ese día. Los parientes se
describen con `LOSEP.Vinculo`, que ya usa los mismos grados.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil LOSEP

/-! ## Art. 19: notificación al Registro Civil -/

/-- Lo que una autoridad debe notificar al Registro Civil. -/
inductive HechoNotificable where
  | nacimiento
  | defuncion
  /-- Cualquier otro acto del estado civil: matrimonio, unión de hecho, sentencia. -/
  | otroActo
  deriving Repr, DecidableEq

/-- Art. 19: la autoridad obligada a notificar "tiene un plazo de hasta treinta días a
partir de la celebración del acto." Y: "En el caso de nacimientos y defunciones, el plazo
de notificaciones no deberá exceder de tres días de ocurrido el hecho." -/
def plazoParaNotificar : HechoNotificable → Nat
  | .nacimiento | .defuncion => 3
  | .otroActo => 30

/-- La notificación llegó dentro del plazo del Art. 19. El mismo día del hecho cuenta como
cero días. -/
def notificacionATiempo (h : HechoNotificable) (dias : Nat) : Bool :=
  decide (dias ≤ plazoParaNotificar h)

/-- Art. 19: "Su inobservancia será causal de destitución del funcionario." -/
def causalDeDestitucionPorNotificar (h : HechoNotificable) (dias : Nat) : Bool :=
  !notificacionATiempo h dias

example : notificacionATiempo .nacimiento 3 = true ∧ notificacionATiempo .nacimiento 4 = false ∧
    notificacionATiempo .otroActo 30 = true ∧ notificacionATiempo .otroActo 31 = false := by decide

/-- El Art. 19 cuenta como el plazo en días de calendario del
COGEP: son días corridos y no hábiles, porque el artículo dice plazo. -/
theorem notificacion_como_plazo (h : HechoNotificable) (hecho acto : Nat) (ha : hecho ≤ acto) :
    notificacionATiempo h (acto - hecho) = COGEP.enPlazo (plazoParaNotificar h) hecho acto := by
  simp [notificacionATiempo, COGEP.enPlazo, ha]

/-! ## Arts. 25 y 31: inscripción ordinaria y extraordinaria -/

/-- Dónde ocurrió el parto. -/
inductive LugarDelParto where
  | centroDeSalud
  | fueraDeCentroDeSalud
  deriving Repr, DecidableEq

/-- Art. 31: los nacidos en hospitales o centros de salud se inscriben "durante los tres días
posteriores al nacimiento". "Las inscripciones efectuadas dentro este plazo legal concedido
se llamarán ordinarias." -/
def seLlamaOrdinaria (dias : Nat) : Bool := decide (dias ≤ 3)

/-- Art. 31, inciso tercero: "Pasados los noventa días de ocurrido el hecho, se considerarán
extraordinarias". -/
def extraordinariaPorNoventaDias (dias : Nat) : Bool := decide (90 < dias)

/-- El Art. 31 solo no clasifica las inscripciones de los días 4 a 90: ni ordinarias ni
extraordinarias. -/
theorem franja_sin_nombre (d : Nat) :
    (seLlamaOrdinaria d = false ∧ extraordinariaPorNoventaDias d = false) ↔ 4 ≤ d ∧ d ≤ 90 := by
  simp only [seLlamaOrdinaria, extraordinariaPorNoventaDias, decide_eq_false_iff_not]
  omega

/-- Días en que la inscripción todavía no es extraordinaria: tres si el parto fue en un centro
de salud (Art. 31, inciso primero) y noventa si fue en otro lugar, el único plazo que el
artículo da para ese caso (I-3201). -/
def plazoDeInscripcion : LugarDelParto → Nat
  | .centroDeSalud => 3
  | .fueraDeCentroDeSalud => 90

/-- Art. 25: "La inscripción de los hechos y actos relativos al estado civil de las personas
que se realicen fuera de los plazos determinados en esta Ley se considerarán
extraordinarias." -/
def esExtraordinaria (l : LugarDelParto) (dias : Nat) : Bool :=
  decide (plazoDeInscripcion l < dias)

/-- En un centro de salud, lo que no se llama ordinario es extraordinario: la lectura elegida
cierra la franja. -/
theorem centro_de_salud_sin_franja (d : Nat) :
    esExtraordinaria .centroDeSalud d = !seLlamaOrdinaria d := by
  rw [Bool.eq_iff_iff]
  simp only [esExtraordinaria, seLlamaOrdinaria, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  simp only [plazoDeInscripcion]
  omega

/-- Pasados los noventa días la inscripción es extraordinaria en cualquier lugar, como dice el
inciso tercero. -/
theorem noventa_dias_en_todo_caso (l : LugarDelParto) (d : Nat)
    (h : extraordinariaPorNoventaDias d = true) : esExtraordinaria l d = true := by
  simp only [extraordinariaPorNoventaDias, esExtraordinaria, decide_eq_true_eq] at h ⊢
  cases l <;> simp only [plazoDeInscripcion] <;> omega

example : esExtraordinaria .centroDeSalud 3 = false ∧ esExtraordinaria .centroDeSalud 4 = true ∧
    esExtraordinaria .fueraDeCentroDeSalud 90 = false ∧
    esExtraordinaria .fueraDeCentroDeSalud 91 = true := by decide

/-- El Art. 19 da para notificar los mismos tres días que el Art. 31 da para inscribir, y el
Art. 31 exige la notificación previa. Si el centro de salud notifica el último día y la
inscripción se hace al siguiente, la notificación fue oportuna y la inscripción ya es
extraordinaria. -/
theorem notificar_a_tiempo_no_asegura_la_ordinaria :
    plazoDeInscripcion .centroDeSalud = plazoParaNotificar .nacimiento ∧
      notificacionATiempo .nacimiento (plazoParaNotificar .nacimiento) = true ∧
      esExtraordinaria .centroDeSalud (plazoParaNotificar .nacimiento + 1) = true := by decide

/-- Art. 31: los nombres se indican al inscribir, "dejando a salvo el derecho a modificarlos en
el plazo de noventa días." Se cuentan desde el nacimiento, como los del inciso siguiente
(I-3202). -/
def puedeModificarseElNombreDelRecienNacido (dias : Nat) : Bool := decide (dias ≤ 90)

/-- La modificación de los nombres termina justo cuando la inscripción pasa a ser extraordinaria
en todo caso. -/
theorem nombres_hasta_lo_extraordinario (d : Nat) :
    puedeModificarseElNombreDelRecienNacido d = !extraordinariaPorNoventaDias d := by
  rw [Bool.eq_iff_iff]
  simp only [puedeModificarseElNombreDelRecienNacido, extraordinariaPorNoventaDias,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Vía por la que se inscribe un nacimiento. -/
inductive Via where
  | administrativa
  | judicial
  deriving Repr, DecidableEq

/-- Art. 31: "Para el caso de personas mayores de 18 años, la inscripción de su nacimiento se
efectuará mediante vía judicial." Se lee desde los dieciocho años cumplidos (I-3203). -/
def viaDeInscripcion (edad : Nat) : Via :=
  if esMayorDeEdad edad then .judicial else .administrativa

theorem via_judicial_iff_mayor (e : Nat) :
    viaDeInscripcion e = .judicial ↔ esMayorDeEdad e = true := by
  unfold viaDeInscripcion
  split <;> simp_all

example : viaDeInscripcion 17 = .administrativa ∧ viaDeInscripcion 18 = .judicial := by decide

/-- Art. 26: en las extraordinarias se piden "los mismos requisitos requeridos para las
ordinarias, con la verificación previa de la existencia de una inscripción sobre el mismo
hecho o acto jurídico". `verificado` dice si se buscó; `yaInscrito`, si apareció otra. -/
def procedeLaInscripcion (requisitosDeLaOrdinaria extraordinaria verificado yaInscrito : Bool) :
    Bool :=
  requisitosDeLaOrdinaria && (!extraordinaria || (verificado && !yaInscrito))

/-- Una inscripción tardía nunca es más fácil que una a tiempo. -/
theorem extraordinaria_mas_exigente (r v y : Bool)
    (h : procedeLaInscripcion r true v y = true) : procedeLaInscripcion r false v y = true := by
  revert h
  cases r <;> cases v <;> cases y <;> decide

/-! ## Arts. 27 y 28: nacido vivo y prueba del nacimiento -/

/-- Art. 27: es nacido vivo quien, "expulsado o extraído completamente del cuerpo de la madre", respira o
da "cualquier otra señal de vida, como latidos del corazón, pulsaciones del cordón umbilical o
movimientos efectivos de los músculos de contracción voluntaria", "independientemente de la duración
del embarazo". Las semanas y el corte del cordón se reciben para dejar claro que no cuentan. -/
def nacidoVivo (separadoCompletamente respiraODaSenalDeVida : Bool) (_semanas : Nat)
    (_cordonCortado : Bool) : Bool :=
  separadoCompletamente && respiraODaSenalDeVida

/-- Todo nacido vivo tiene existencia legal según el Art. 60 del Código Civil. -/
theorem nacido_vivo_existe (s v c : Bool) (n : Nat) (h : nacidoVivo s v n c = true) :
    Preliminar.existioLegalmente s (!v) = true := by
  simp only [nacidoVivo, Bool.and_eq_true] at h
  simp [Preliminar.existioLegalmente, h.1, h.2]

/-- El Código Civil presume la vida y el Art. 27 pide una señal. Si nadie registró señales y nadie probó
lo contrario, hay existencia legal y no hay informe de nacido vivo. -/
theorem sin_senal_registrada (n : Nat) (c : Bool) :
    Preliminar.existioLegalmente true false = true ∧ nacidoVivo true false n c = false := ⟨rfl, rfl⟩

/-- Informe estadístico de nacido vivo. -/
structure InformeDeNacidoVivo where
  lugar : LugarDelParto
  /-- Lo legalizó el profesional de la salud que atendió el parto. -/
  firmaDelProfesional : Bool := false
  /-- El establecimiento no cuenta con ese profesional para firmar. -/
  faltaElProfesional : Bool := false
  firmaDelDirector : Bool := false
  testigos : Nat := 0
  deriving Repr

/-- Art. 28: el informe va "legalizado por el profesional de la salud del establecimiento médico
que atendió el parto. Excepcionalmente, a falta de dicho profesional, suscribirá el mencionado
informe el director del establecimiento de salud respectivo." "Para los demás casos", se
llena "con la declaración de dos testigos". -/
def pruebaElNacimiento (i : InformeDeNacidoVivo) : Bool :=
  match i.lugar with
  | .centroDeSalud => i.firmaDelProfesional || (i.faltaElProfesional && i.firmaDelDirector)
  | .fueraDeCentroDeSalud => decide (2 ≤ i.testigos)

/-- La firma del director no vale si el profesional que atendió el parto podía firmar, y los
testigos no reemplazan a ninguno de los dos en un centro de salud. -/
example :
    pruebaElNacimiento { lugar := .centroDeSalud, firmaDelDirector := true, testigos := 2 }
      = false ∧
    pruebaElNacimiento
      { lugar := .centroDeSalud, faltaElProfesional := true, firmaDelDirector := true } = true ∧
    pruebaElNacimiento { lugar := .fueraDeCentroDeSalud, testigos := 1 } = false := by decide

/-! ## Arts. 32 y 43: quién pide la inscripción -/

/-- Quien pide inscribir un nacimiento. -/
inductive Solicitante where
  | progenitor (edad : Nat)
  /-- Cónyuge o conviviente de la persona inscrita. -/
  | parejaDelInscrito
  /-- `habil` es la habilidad "para el efecto" del Art. 32, numeral 2. -/
  | pariente (vinculo : Vinculo) (edad : Nat) (habil : Bool)
  /-- Representante de una institución del sistema de protección de la niñez. Dice si tiene a la
  persona menor de edad, de identidad desconocida, bajo su cargo. -/
  | institucionDeNinez (aSuCargo : Bool)
  /-- Representante de una entidad que alberga a personas abandonadas. -/
  | albergue
  /-- Un tercero; dice si tiene poder especial del o los progenitores. -/
  | tercero (poderEspecial : Bool)
  deriving Repr, DecidableEq

/-- Art. 32: están obligados, en su orden, el padre o la madre; "los parientes hasta el cuarto
grado de consanguinidad y segundo de afinidad mayores de 18 años y hábiles para el efecto";
y la institución que tenga "bajo su cargo y responsabilidad el menor del cual se desconoce su
identidad". El resultado es el puesto en ese orden. -/
def ordenDelObligado : Solicitante → Option Nat
  | .progenitor _ => some 1
  | .pariente v e h => if parienteHasta 4 2 v && esMayorDeEdad e && h then some 2 else none
  | .institucionDeNinez c => if c then some 3 else none
  | .parejaDelInscrito | .albergue | .tercero _ => none

/-- Art. 32: "Cuando comparezca una tercera persona que no esté obligada a inscribir un
nacimiento, la filiación se hará constar en el poder especial". -/
def puedePedirLaInscripcion (s : Solicitante) : Bool :=
  (ordenDelObligado s).isSome || s == .tercero true

/-- Art. 32, numeral 4: "niñas, niños o adolescentes progenitores no requerirán la presencia o el
acompañamiento de un representante legal para la inscripción de sus hijas o hijos." La edad
del progenitor no cambia nada; la de los demás parientes, sí. -/
theorem progenitor_de_cualquier_edad (e : Nat) (v : Vinculo) (h : Bool) :
    ordenDelObligado (.progenitor e) = some 1 ∧
      (esMenorDeEdad e = true → ordenDelObligado (.pariente v e h) = none) := by
  refine ⟨rfl, fun hm => ?_⟩
  simp only [esMenorDeEdad, Bool.not_eq_true'] at hm
  simp [ordenDelObligado, hm]

/-- Art. 32: "En caso de que la madre esté imposibilitada físicamente y ninguno de los obligados
para la inscripción del nacimiento esté disponible, el profesional de la salud o quien atendió
el parto tiene la obligación de notificar y solicitar la inscripción". -/
def profesionalDebePedirla (madreImposibilitada algunObligadoDisponible : Bool) : Bool :=
  madreImposibilitada && !algunObligadoDisponible

/-- Art. 43: el nacimiento de una persona fallecida lo piden el padre o la madre, "El o la cónyuge
o conviviente", "Los parientes hasta cuarto grado de consanguinidad y segundo de afinidad
mayores de 18 años", la institución de protección de la niñez y "las entidades encargadas del
albergue de personas abandonadas". -/
def puedeInscribirAPersonaFallecida : Solicitante → Bool
  | .progenitor _ | .parejaDelInscrito | .institucionDeNinez _ | .albergue => true
  | .pariente v e _ => parienteHasta 4 2 v && esMayorDeEdad e
  | .tercero _ => false

/-- Todo obligado del Art. 32 puede también inscribir el nacimiento de una persona fallecida. El
tercero con poder, no: el Art. 43 no lo nombra. -/
theorem obligado_inscribe_a_fallecido (s : Solicitante) (h : (ordenDelObligado s).isSome = true) :
    puedeInscribirAPersonaFallecida s = true := by
  cases s with
  | pariente v e a =>
    simp only [ordenDelObligado] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp [puedeInscribirAPersonaFallecida, hc.1.1, hc.1.2]
    · simp at h
  | parejaDelInscrito | albergue => rfl
  | tercero p => simp [ordenDelObligado] at h
  | progenitor _ | institucionDeNinez _ => rfl

example : puedePedirLaInscripcion (.tercero true) = true ∧
    puedeInscribirAPersonaFallecida (.tercero true) = false ∧
    puedePedirLaInscripcion .parejaDelInscrito = false ∧
    puedeInscribirAPersonaFallecida .parejaDelInscrito = true := by decide

/-- Un primo hermano (cuarto grado) de 18 años puede; uno de 17, no; un cuñado (segundo de
afinidad) puede. -/
example : ordenDelObligado (.pariente (.consanguinidad 4) 18 true) = some 2 ∧
    ordenDelObligado (.pariente (.consanguinidad 4) 17 true) = none ∧
    ordenDelObligado (.pariente (.afinidad 2) 30 true) = some 2 ∧
    ordenDelObligado (.pariente (.afinidad 3) 30 true) = none := by decide

/-- Art. 42: si el padre o la madre "no puede o no sabe firmar, se tomará una huella digital y dos
testigos idóneos darán fe de la imposibilidad de firmar." -/
def firmaSuplida (puedeFirmar firma huella : Bool) (testigosIdoneos : Nat) : Bool :=
  if puedeFirmar then firma else huella && decide (2 ≤ testigosIdoneos)

example : firmaSuplida false false true 1 = false ∧ firmaSuplida false false true 2 = true ∧
    firmaSuplida true false true 2 = false := by decide

end LeyesEcuador.IdentidadCivil
