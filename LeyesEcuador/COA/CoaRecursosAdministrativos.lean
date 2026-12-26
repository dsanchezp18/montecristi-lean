import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.COGEP.Recursos
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion

/-!
# Apelación y recurso extraordinario de revisión (Código Orgánico Administrativo, Arts. 217 a 234)

Autor: Daniel Sánchez

Qué se puede impugnar ante la propia administración, en qué tiempo, ante quién y con qué efecto.
También cuándo un acto causa estado y cuándo es firme, que no es lo mismo.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha)

/-! ## Arts. 217, 219 y 224: qué se apela y hasta cuándo -/

/-- Art. 224: "El término para la interposición del recurso de apelación es de diez días contados a
partir de la notificación del acto administrativo". -/
def terminoParaApelarElActo : Nat := 10

/-- Es el mismo término de la apelación judicial en materias generales (COGEP, Art. 257). -/
theorem apelar_igual_que_en_juicio :
    terminoParaApelarElActo = COGEP.terminoParaApelar .general := rfl

/-- Lo que se quiere apelar. -/
structure Apelacion where
  esActoAdministrativo : Bool
  dictadoPorLaMaximaAutoridad : Bool
  /-- La persona ya escogió la vía judicial. -/
  eligioViaJudicial : Bool
  notificacion : Nat
  interposicion : Nat
  deriving Repr, DecidableEq

/-- Art. 217: "Solo el acto administrativo puede ser impugnado en vía administrativa" y "La elección
de la vía judicial impide la impugnación en vía administrativa." Art. 219: "El acto expedido por la
máxima autoridad administrativa, solo puede ser impugnado en vía judicial." Más el término del
Art. 224. -/
def apelacionProcede (cal : COGEP.Calendario) (a : Apelacion) : Bool :=
  a.esActoAdministrativo && !a.dictadoPorLaMaximaAutoridad && !a.eligioViaJudicial &&
    (decide (a.interposicion = a.notificacion) ||
      COGEP.enTermino cal terminoParaApelarElActo a.notificacion a.interposicion)

/-- Notificado un lunes, se apela hasta el lunes de dos semanas después. -/
example : apelacionProcede (COGEP.semanaHabil []) ⟨true, false, false, 0, 14⟩ = true ∧
    apelacionProcede (COGEP.semanaHabil []) ⟨true, false, false, 0, 15⟩ = false := by decide

/-- La demanda ante el tribunal tiene un término nueve veces más largo que la apelación (COGEP,
Art. 306, numeral 1). -/
theorem demandar_da_mas_tiempo_que_apelar :
    COGEP.tiempoParaDemandar .subjetiva = .termino (9 * terminoParaApelarElActo) := rfl

/-- Quien todavía puede apelar también está a tiempo de demandar. -/
theorem a_tiempo_de_apelar_a_tiempo_de_demandar (cal : COGEP.Calendario) (n d : Nat)
    (h : COGEP.enTermino cal terminoParaApelarElActo n d = true) :
    COGEP.demandaSubjetivaOportuna cal n d = true :=
  COGEP.enTermino_mono_dias cal (by decide) h

/-! ## Art. 218: causar estado y ser firme -/

/-- Situación de un acto notificado. -/
structure SituacionDelActo where
  /-- Es producto de un recurso de apelación. -/
  resuelveUnaApelacion : Bool
  /-- Venció el término para apelar sin que se apelara. -/
  vencioElTerminoSinApelar : Bool
  /-- Hay una demanda contencioso administrativa contra el acto. -/
  demandado : Bool
  /-- Queda abierta alguna impugnación, administrativa o judicial. -/
  admiteImpugnacion : Bool
  deriving Repr, DecidableEq

/-- Art. 218: causa estado cuando "Se ha expedido un acto administrativo producto del recurso de
apelación", "Ha fenecido el plazo para interposición del recurso de apelación y no se ha ejercido el
derecho" o "Se ha interpuesto acción contenciosa administrativa respecto del acto del que se
trate". -/
def causaEstado (s : SituacionDelActo) : Bool :=
  s.resuelveUnaApelacion || s.vencioElTerminoSinApelar || s.demandado

/-- Art. 218: "El acto administrativo es firme cuando no admite impugnación en ninguna vía." -/
def esFirme (s : SituacionDelActo) : Bool := !s.admiteImpugnacion

/-- Un acto demandado ya causó estado y todavía no es firme: las dos cosas no coinciden. -/
theorem causar_estado_no_es_ser_firme :
    causaEstado ⟨false, false, true, true⟩ = true ∧ esFirme ⟨false, false, true, true⟩ = false :=
  ⟨rfl, rfl⟩

/-! ## Arts. 221, 223, 225, 227 y 228: trámite y resolución -/

/-- Art. 221: si faltan requisitos, se completa "en el término de cinco días". Art. 225: los hechos
nuevos se ponen a disposición "en un término de cinco días". -/
def terminoParaCompletarLaImpugnacion : Nat := 5
def terminoParaAlegarSobreHechosNuevos : Nat := 5

/-- Art. 223: "La resolución de la impugnación, en ningún caso podrá agravar la situación inicial de
la persona interesada." Sanción que queda tras la impugnación, si la autoridad quisiera fijar
`propuesta`. -/
def sancionTrasImpugnar (inicial propuesta : Nat) : Nat := min inicial propuesta

theorem impugnar_no_empeora (i p : Nat) : sancionTrasImpugnar i p ≤ i := Nat.min_le_left i p

/-- Art. 227: la nulidad del procedimiento se declara "únicamente si la causa que la provoca tiene
influencia en la decisión del proceso". -/
def seAnulaElProcedimiento (hayVicio influyeEnLaDecision : Bool) : Bool :=
  hayVicio && influyeEnLaDecision

/-- Qué hace quien resuelve la apelación con un acto nulo. -/
inductive SalidaTrasLaNulidad where
  | resuelveElFondo
  | ordenaUnActoSustitutivo
  deriving Repr, DecidableEq

/-- Art. 228: cuando "no se requieran actuaciones adicionales que el órgano que resuelve el recurso
esté impedido de ejecutarlas por sí mismo", "se resolverá sobre el fondo del asunto". Si no, se
dispone que el órgano competente "corrija los vicios que motivan la nulidad y emita el acto
administrativo sustitutivo". -/
def salidaTrasLaNulidad (faltanActuacionesQueNoPuedeHacer : Bool) : SalidaTrasLaNulidad :=
  if faltanActuacionesQueNoPuedeHacer then .ordenaUnActoSustitutivo else .resuelveElFondo

/-! ## Art. 229: suspensión del acto impugnado -/

/-- Pedido de suspender la ejecución. -/
structure PedidoDeSuspension where
  /-- Día en que se interpuso el recurso. -/
  recurso : Nat
  pedido : Nat
  /-- La ejecución puede causar perjuicios de imposible o difícil reparación. -/
  perjuicioIrreparable : Bool
  /-- La impugnación se funda en una causa de nulidad de pleno derecho. -/
  fundadaEnNulidad : Bool
  deriving Repr, DecidableEq

/-- Art. 229: el recurso "no suspenderá la ejecución del acto impugnado, salvo que la persona
interesada lo solicite dentro del término de tres días", y cuando "concurran las siguientes
circunstancias": "Que la ejecución pueda causar perjuicios de imposible o difícil reparación" y "Que
la impugnación se fundamente en alguna de las causas de nulidad de pleno derecho". Los tres días se
cuentan desde que se interpone el recurso (I-2015). -/
def puedeSuspenderse (cal : COGEP.Calendario) (p : PedidoDeSuspension) : Bool :=
  COGEP.enTermino cal 3 p.recurso p.pedido &&
    p.perjuicioIrreparable && p.fundadaEnNulidad

/-- Respuesta al pedido: `none` si no la hubo. Art. 229: la falta de resolución "se entenderá como
negativa tácita". -/
def suspendido (puede : Bool) (respuesta : Option Bool) : Bool := puede && respuesta.getD false

theorem silencio_no_suspende (p : Bool) : suspendido p none = false := by cases p <;> rfl

/-- Un perjuicio irreparable no basta por sí solo. -/
example : puedeSuspenderse (COGEP.semanaHabil []) ⟨0, 1, true, false⟩ = false ∧
    puedeSuspenderse (COGEP.semanaHabil []) ⟨0, 3, true, true⟩ = true ∧
    puedeSuspenderse (COGEP.semanaHabil []) ⟨0, 4, true, true⟩ = false := by decide

/-! ## Arts. 230 y 231: plazo para resolver la apelación -/

/-- Art. 230: "El plazo máximo para resolver y notificar la resolución es de un mes contado desde la
fecha de interposición." -/
def finParaResolverLaApelacion (feriados : List Fecha) (interposicion : Fecha) : Fecha :=
  ultimoDiaDelPlazo feriados interposicion 1

example : finParaResolverLaApelacion [] ⟨2026, 9, 15⟩ = ⟨2026, 10, 16⟩ := by decide

/-- Art. 231: en contratación pública se apela en "término de tres días contados desde la
notificación" y se resuelve "en un término no mayor a siete días desde la interposición del
recurso". -/
def terminoParaApelarEnContratacion : Nat := 3
def terminoParaResolverEnContratacion : Nat := 7

/-- El recurso completo en contratación pública cabe en los diez días que los demás tienen solo para
apelar. -/
theorem contratacion_en_diez_dias :
    terminoParaApelarEnContratacion + terminoParaResolverEnContratacion =
      terminoParaApelarElActo := rfl

/-- Art. 231: el recurso "no suspende la ejecución del acto administrativo impugnado". Pero si no se
resuelve en el término, el SERCOP "suspenderá en el portal institucional la continuación del
procedimiento hasta la resolución del recurso interpuesto". `resuelto` es el día de la
resolución. -/
def contratacionSuspendida (cal : COGEP.Calendario) (interposicion hoy : Nat)
    (resuelto : Option Nat) : Bool :=
  decide (interposicion < hoy) &&
    !COGEP.enTermino cal terminoParaResolverEnContratacion interposicion hoy &&
    (match resuelto with
      | some r => decide (hoy < r)
      | none => true)

/-- Recurso del lunes: desde el jueves de la semana siguiente, sin respuesta, el proceso se detiene
hasta que se resuelva. -/
example : contratacionSuspendida (COGEP.semanaHabil []) 0 9 none = false ∧
    contratacionSuspendida (COGEP.semanaHabil []) 0 10 none = true ∧
    contratacionSuspendida (COGEP.semanaHabil []) 0 15 (some 14) = false := by decide

/-! ## Arts. 232 a 234: recurso extraordinario de revisión -/

/-- Las cinco causas del Art. 232. -/
inductive CausaDeRevision where
  /-- Causa 1: error de hecho que resulta de los propios documentos del expediente. -/
  | errorDeHecho
  /-- Causa 2: error de derecho. -/
  | errorDeDerecho
  /-- Causa 3: documentos nuevos de valor esencial que no se pudieron aportar antes. -/
  | documentosNuevos
  /-- Causa 4: influyeron actos declarados nulos o pruebas declaradas falsas. -/
  | actosNulosOPruebasFalsas
  /-- Causa 5: conducta punible declarada en sentencia ejecutoriada. -/
  | conductaPunible
  deriving Repr, DecidableEq

/-- Art. 232: la causa 1, "dentro del plazo de un año siguiente a la fecha de la notificación de la
resolución impugnada". "En los demás casos, el término es de veinte días contados desde la fecha en
que se tiene conocimiento de los documentos de valor esencial o desde la fecha en que se ha
ejecutoriado o quedado firme la declaración de nulidad o falsedad."

`hecho` es la fecha en que se conocieron los documentos o quedó firme la sentencia o declaración. El
artículo no dice desde cuándo corre para el error de derecho; aquí corre desde la notificación
(I-2016). -/
def limiteDeLaRevision (feriados : List Fecha) (notificacion hecho : Fecha) :
    CausaDeRevision → Fecha
  | .errorDeHecho => ultimoDiaDelPlazoEnAnios feriados notificacion 1
  | .errorDeDerecho => ultimoDiaDelTermino feriados [] notificacion 20
  | _ => ultimoDiaDelTermino feriados [] hecho 20

/-- El recurso procede contra un acto que "ha causado estado" y no "cuando el asunto ha sido
resuelto en vía judicial" (Art. 232). -/
def revisionProcede (feriados : List Fecha) (s : SituacionDelActo) (resueltoEnViaJudicial : Bool)
    (c : CausaDeRevision) (notificacion hecho hoy : Fecha) : Bool :=
  causaEstado s && !resueltoEnViaJudicial &&
    hoy.noDespues (limiteDeLaRevision feriados notificacion hecho c)

set_option maxRecDepth 4000 in
/-- Un acto notificado el martes 1 de septiembre de 2026. Con un error de hecho hay hasta el 2 de
septiembre de 2027; con uno de derecho, hasta el 29 de septiembre de 2026. El término para apelar
vence el 15, así que quien no apeló tiene dos semanas para alegar el error de derecho. -/
theorem error_de_hecho_y_de_derecho :
    limiteDeLaRevision [] ⟨2026, 9, 1⟩ ⟨2026, 9, 1⟩ .errorDeHecho = ⟨2027, 9, 2⟩ ∧
      limiteDeLaRevision [] ⟨2026, 9, 1⟩ ⟨2026, 9, 1⟩ .errorDeDerecho = ⟨2026, 9, 29⟩ ∧
      ultimoDiaDelTermino [] [] ⟨2026, 9, 1⟩ terminoParaApelarElActo = ⟨2026, 9, 15⟩ := by decide

/-- Un documento descubierto años después reabre el caso: su límite no depende de cuándo se notificó
la resolución. -/
theorem documento_nuevo_no_mira_la_notificacion (fs : List Fecha) (n1 n2 h : Fecha) :
    limiteDeLaRevision fs n1 h .documentosNuevos = limiteDeLaRevision fs n2 h .documentosNuevos :=
  rfl

/-- Art. 233: no se admite el recurso que "no se funde en alguna de las causales previstas" o si "se
hayan desestimado en cuanto al fondo otras revisiones de terceros sustancialmente iguales". -/
def revisionAdmisible (fundadaEnUnaCausal yaDesestimadasOtrasIguales : Bool) : Bool :=
  fundadaEnUnaCausal && !yaDesestimadasOtrasIguales

/-- Art. 233: "Transcurrido el término de veinte días desde la interposición del recurso sin haberse
dictado y notificado la admisión del recurso, se entenderá desestimado." Art. 234: admitido, "debe
ser resuelto en el plazo de un mes", y si no, "se entiende desestimado". Fecha hasta la que hay que
esperar antes de darlo por negado. -/
def finDeLaEsperaPorLaRevision (feriados : List Fecha) (interposicion : Fecha)
    (admision : Option Fecha) : Fecha :=
  match admision with
  | none => ultimoDiaDelTermino feriados [] interposicion 20
  | some a => ultimoDiaDelPlazo feriados a 1

set_option maxRecDepth 4000 in
example : finDeLaEsperaPorLaRevision [] ⟨2026, 9, 1⟩ none = ⟨2026, 9, 29⟩ ∧
    finDeLaEsperaPorLaRevision [] ⟨2026, 9, 1⟩ (some ⟨2026, 9, 29⟩) = ⟨2026, 10, 30⟩ := by decide

end LeyesEcuador.COA
