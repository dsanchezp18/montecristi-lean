import LeyesEcuador.CodigoCivil.Parentesco
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Ninez.ConaPrincipios

/-!
# Medidas de protección y procedimiento administrativo (Código de la Niñez y Adolescencia, Arts. 205 a 247)

Autor: Daniel Sánchez

Las Juntas Cantonales de Protección de Derechos (Arts. 206 y 207), las entidades de atención (Arts.
212 y 213), qué autoridad dispone cada medida (Arts. 217 y 218), el acogimiento (Arts. 221 a 232),
los pasos y tiempos del procedimiento administrativo (Arts. 235 a 244) y la suspensión de las
entidades (Art. 247). Incluye las medidas que agregó la ley publicada el 2 de octubre de 2026 para
víctimas de reclutamiento.
-/

namespace LeyesEcuador.Ninez

open COGEP (Calendario enTermino enPlazo semanaHabil habilesTranscurridos)

/-! ## Arts. 206 y 207: juntas cantonales -/

/-- Art. 206, letra h): la junta reporta "en el plazo máximo de cuarenta y ocho horas, las alertas
sobre el reclutamiento, uso o utilización de niñas, niños y adolescentes con fines delictivos". -/
def alertaDeReclutamientoATiempo (horas : Nat) : Bool := decide (horas ≤ 48)

/-- Art. 207: la junta "se integrará con tres miembros principales y sus respectivos suplentes". -/
def juntaBienIntegrada (principales suplentes : Nat) : Bool := principales == 3 && suplentes == 3

/-- Art. 207: "Durarán tres años en sus funciones y podrán ser reelegidos por una sola vez." -/
def puedeSerElegidoALaJunta (periodosAnteriores : Nat) : Bool := decide (periodosAnteriores ≤ 1)

/-- Años máximos en la junta. -/
theorem seis_anios_en_la_junta (p : Nat) (h : puedeSerElegidoALaJunta p = true) : 3 * (p + 1) ≤ 6 := by
  simp only [puedeSerElegidoALaJunta, decide_eq_true_eq] at h
  omega

/-! ## Arts. 212, 213 y 247: entidades de atención -/

/-- Art. 212: "El registro de las entidades de atención tendrá una vigencia de dos años renovables
indefinidamente." -/
def registroVigente (meses diasSueltos : Nat) (revocado : Bool) : Bool :=
  !revocado && !masDeMeses 24 meses diasSueltos

/-- Art. 213, letra b): "Multa de quinientos a cinco mil dólares, que se duplicará en caso de
reincidencia". -/
def multaDeEntidadValida (reincide : Bool) (monto : Centavos) : Bool :=
  let k := if reincide then 2 else 1
  decide (k * usd 500 ≤ monto) && decide (monto ≤ k * usd 5000)

example : multaDeEntidadValida false (usd 5000) = true ∧ multaDeEntidadValida true (usd 5000) = true ∧
    multaDeEntidadValida true (usd 999) = false ∧ multaDeEntidadValida true (usd 10000) = true := by decide

/-- Art. 213, letra c): "Suspensión de funcionamiento, por un período de tres meses a dos años". -/
def suspensionDeEntidadValida (meses : Nat) : Bool := decide (3 ≤ meses) && decide (meses ≤ 24)

/-- Efecto del Art. 247 sobre el funcionamiento. -/
inductive SancionEspecial where
  | ninguna
  | suspensionDias (n : Nat)
  | suspensionUnMes
  | clausuraDefinitiva
  deriving Repr, DecidableEq

/-- Art. 247: las entidades que violen o amenacen los derechos "serán sancionados con suspensión de
cinco días, la primera vez, un mes la segunda y con clausura definitiva la tercera vez." `vez`
cuenta la sanción actual. -/
def sancionEspecial (vez : Nat) : SancionEspecial :=
  match vez with
  | 0 => .ninguna
  | 1 => .suspensionDias 5
  | 2 => .suspensionUnMes
  | _ => .clausuraDefinitiva

/-! ## Arts. 217 y 218: medidas y autoridad -/

/-- Medidas de protección del Art. 217. -/
inductive MedidaDeProteccion where
  | apoyoALaFamilia
  | cuidadoEnElHogar
  | reinsercionFamiliar
  | insercionEnPrograma
  | alejamientoTemporal
  | custodiaDeEmergencia
  /-- Numeral 7, agregado en 2026. -/
  | especializadaPorReclutamiento
  /-- Numeral 8, agregado en 2026. -/
  | reforzadaParaQuienDeclara
  | acogimientoFamiliar
  | acogimientoInstitucional
  | adopcion
  deriving Repr, DecidableEq

/-- Art. 217: "Son medidas judiciales: el acogimiento familiar, el acogimiento institucional y la
adopción." -/
def MedidaDeProteccion.esJudicial : MedidaDeProteccion → Bool
  | .acogimientoFamiliar | .acogimientoInstitucional | .adopcion => true
  | _ => false

inductive AutoridadDeProteccion where
  | juez
  | juntaCantonal
  | entidadDeAtencion
  deriving Repr, DecidableEq

/-- Art. 218: "Las medidas judiciales de protección sólo pueden ser ordenadas por los Jueces de la
Niñez y Adolescencia." Las administrativas, "por los Jueces de la Niñez y Adolescencia y las Juntas
Cantonales de Protección de Derechos". Y: "Las entidades de atención sólo podrán ordenar medidas
administrativas de protección, en los casos expresamente previstos en el presente Código." -/
def puedeDisponer (a : AutoridadDeProteccion) (m : MedidaDeProteccion) (casoExpreso : Bool) : Bool :=
  match a with
  | .juez => true
  | .juntaCantonal => !m.esJudicial
  | .entidadDeAtencion => !m.esJudicial && casoExpreso

/-- Fuera del juez, nadie separa a un niño de su familia con un acogimiento. -/
theorem acogimiento_solo_del_juez (a : AutoridadDeProteccion) (e : Bool)
    (h : puedeDisponer a .acogimientoFamiliar e = true) : a = .juez := by
  cases a <;> cases e <;> simp_all [puedeDisponer, MedidaDeProteccion.esJudicial]

/-- Art. 217, numeral 6: la custodia de emergencia dura "hasta por setenta y dos horas, tiempo en el
cual el Juez dispondrá la medida de protección que corresponda." -/
def custodiaDeEmergenciaVigente (horas : Nat) : Bool := decide (horas ≤ 72)

/-- Art. 217, numeral 8: medidas reforzadas para quienes "proporcionen información o rindan
declaración o testimonio sobre hechos relacionados con su reclutamiento, uso o utilización". Si hay
riesgo para su integridad o la de su familia, "se adoptarán medidas de protección física y
reubicación temporal". Devuelve si hay medidas reforzadas y si hay reubicación. -/
def medidasParaQuienDeclara (declaraSobreSuReclutamiento hayRiesgo : Bool) : Bool × Bool :=
  (declaraSobreSuReclutamiento, declaraSobreSuReclutamiento && hayRiesgo)

/-! ## Arts. 221 a 232: acogimiento -/

/-- Art. 221: "La situación de pobreza de los progenitores y de los parientes dentro del tercer
grado de consanguinidad en línea recta o colateral no es por sí misma razón suficiente para resolver
el acogimiento familiar." Art. 234: vale también para el institucional, con "las referidas a la
limitación de acogimiento por pobreza". -/
def acogimientoProcede (_pobreza privadoDeSuMedioFamiliar otraRazonSuficiente : Bool) : Bool :=
  privadoDeSuMedioFamiliar && otraRazonSuficiente

/-- La pobreza no cambia el resultado. -/
theorem pobreza_no_justifica_acogimiento (p : Bool) : acogimientoProcede p true false = false := rfl

inductive TipoDeAcogimiento where
  | familiar
  | institucional
  deriving Repr, DecidableEq

/-- Art. 232: el acogimiento institucional cabe "en los casos en que no sea posible el acogimiento
familiar" y "es el último recurso". -/
def tipoDeAcogimiento (hayFamiliaAcogiente : Bool) : TipoDeAcogimiento :=
  if hayFamiliaAcogiente then .familiar else .institucional

/-- Quién paga el aporte económico del Art. 223. -/
inductive QuienAporta where
  | familiares
  | estadoYGobiernosSeccionales
  deriving Repr, DecidableEq

/-- Art. 223: el aporte lo dan "sus familiares hasta el tercer grado de consanguinidad, y en
ausencia o imposibilidad de éstos, por parte del Estado y los gobiernos seccionales". `parientes`
dice si cada uno puede aportar. -/
def quienAporta (parientes : List (CodigoCivil.Consanguinidad × Bool)) : QuienAporta :=
  if parientes.any (fun p => decide (p.1.grado ≤ 3) && p.2) then .familiares
  else .estadoYGobiernosSeccionales

/-- Un tío que puede aportar libera al Estado; un primo hermano, no. -/
example : quienAporta [(CodigoCivil.tioYSobrino, true)] = .familiares ∧
    quienAporta [(CodigoCivil.primosHermanos, true)] = .estadoYGobiernosSeccionales := by decide

/-! ## Arts. 235 a 244: procedimiento administrativo -/

/-- Lo que se tramita por el procedimiento administrativo. -/
inductive AsuntoAdministrativo where
  | medidaDeProteccion
  | infraccionConAmonestacion
  | irregularidadDeEntidad
  deriving Repr, DecidableEq

inductive OrganoSustanciador where
  | juntaDelCanton (canton : Nat)
  | quienRegistroLaEntidad
  deriving Repr, DecidableEq

/-- Art. 235: las medidas de protección y las infracciones con amonestación corresponden "a la Junta
Cantonal de Protección de Derechos del cantón en que se produjo la amenaza, violación de derecho o
infracción." Las irregularidades de las entidades de atención, "a los órganos que registraron y
autorizaron a la entidad infractora." -/
def organoCompetente (a : AsuntoAdministrativo) (cantonDelHecho : Nat) : OrganoSustanciador :=
  match a with
  | .irregularidadDeEntidad => .quienRegistroLaEntidad
  | _ => .juntaDelCanton cantonDelHecho

/-- Art. 236: además del afectado, la Defensoría Pública y las defensorías comunitarias, puede pedir
protección "Cualquier miembro de su familia, hasta el cuarto grado de consanguinidad y segundo de
afinidad" y "Cualquier otra persona o entidad que tenga interés en ello." -/
def puedePedirProteccion (gradoConsanguinidad gradoAfinidad : Option Nat) (esAfectadoODefensoria
    tieneInteres : Bool) : Bool :=
  esAfectadoODefensoria || tieneInteres ||
    (match gradoConsanguinidad with | some g => decide (g ≤ 4) | none => false) ||
    (match gradoAfinidad with | some g => decide (g ≤ 2) | none => false)

/-- Fechas de un procedimiento ante la junta, en días de un mismo calendario. -/
structure ProcedimientoDeProteccion where
  denuncia : Nat
  audiencia : Nat
  /-- Primer y último día de la audiencia de prueba, si la hubo. Son iguales si no hubo receso. -/
  audienciaDePrueba : Option (Nat × Nat)
  resolucion : Nat
  deriving Repr

/-- Día de la última audiencia. -/
def ProcedimientoDeProteccion.ultimaAudiencia (p : ProcedimientoDeProteccion) : Nat :=
  ((p.audienciaDePrueba.map Prod.snd).getD p.audiencia)

/-- Art. 238: la audiencia de pruebas se celebra "a más tardar dentro de los siguientes cinco días
hábiles." Art. 240: la resolución se dicta "en la misma audiencia o a más tardar, dentro de los dos
días hábiles siguientes." Art. 243: "En ningún caso el procedimiento sustanciado ante el organismo
administrativo podrá durar más de treinta días hábiles." El Art. 239
permite además un receso de hasta tres días hábiles en la audiencia de prueba. Los treinta días se
cuentan desde la denuncia (I-1926). -/
def procedimientoATiempo (cal : Calendario) (p : ProcedimientoDeProteccion) : Bool :=
  (match p.audienciaDePrueba with
    | some (d, f) => enTermino cal 5 p.audiencia d && enTermino cal 3 d f
    | none => true) &&
  enTermino cal 2 p.ultimaAudiencia p.resolucion &&
  enTermino cal 30 p.denuncia p.resolucion

/-- Denuncia el lunes 0, audiencia el lunes 28, sin prueba y resolución el miércoles 30: a tiempo.
Si la resolución sale el jueves 31 se pasa de los dos días hábiles. -/
example : procedimientoATiempo (semanaHabil []) ⟨0, 28, none, 30⟩ = true ∧
    procedimientoATiempo (semanaHabil []) ⟨0, 28, none, 31⟩ = false := by decide

/-- Con prueba y receso: audiencia el lunes 7, prueba del lunes 14 al jueves 17 y resolución el
lunes 21. Si la prueba empieza el martes 15, ya son seis días hábiles. -/
example : procedimientoATiempo (semanaHabil []) ⟨0, 7, some (14, 17), 21⟩ = true ∧
    procedimientoATiempo (semanaHabil []) ⟨0, 7, some (15, 15), 16⟩ = false := by decide

/-- La resolución dictada en la misma audiencia está a tiempo. -/
example : procedimientoATiempo (semanaHabil []) ⟨0, 28, none, 28⟩ = true := by decide

/-- El tope de treinta días hábiles manda aunque cada paso haya cumplido el suyo. -/
theorem tope_de_treinta_dias (cal : Calendario) (p : ProcedimientoDeProteccion)
    (h : procedimientoATiempo cal p = true) : enTermino cal 30 p.denuncia p.resolucion = true := by
  simp only [procedimientoATiempo, Bool.and_eq_true] at h
  exact h.2

/-- Art. 237: el organismo avoca conocimiento "Dentro de las cuarenta y ocho horas de conocido el
hecho o recibida la denuncia". -/
def avocaATiempo (horas : Nat) : Bool := decide (horas ≤ 48)

/-- Art. 240: los requerimientos urgentes se cumplen de inmediato "o en su defecto dentro del plazo
de cinco días contados desde la notificación de la resolución correspondiente". -/
def requerimientoCumplidoATiempo (notificacion cumplimiento : Nat) : Bool :=
  enPlazo 5 notificacion cumplimiento

/-- Art. 241: la reposición "debe proponerse en el término de tres días" y la apelación "debe
interponerse en el término de tres días contados desde que se dictó la resolución impugnada o se
denegó la reconsideración". -/
def recursoATiempo (cal : Calendario) (resolucion recurso : Nat) : Bool := enTermino cal 3 resolucion recurso

/-- Art. 241: "Ninguno de estos recursos suspenderán la ejecución de las medidas de protección
adoptadas." -/
def medidaSigueVigente (dispuesta : Bool) (_recursoPendiente : Bool) : Bool := dispuesta

theorem recurso_no_suspende (d r : Bool) : medidaSigueVigente d r = medidaSigueVigente d false := rfl

/-- Art. 242: el desistimiento "no impide que el órgano sustanciador pueda continuar con el
procedimiento, cuando lo estime necesario para la adecuada protección de los derechos". -/
def procedimientoContinua (desistio necesarioParaProteger : Bool) : Bool := !desistio || necesarioParaProteger

/-- Art. 244: negar trámite a una denuncia tiene "multa de 50 a 100 dólares." Exceder los plazos
máximos tiene la multa del Art. 249, de 100 a 500. -/
def multaALaJunta (niegaTramite : Bool) (monto : Centavos) : Bool :=
  if niegaTramite then decide (usd 50 ≤ monto) && decide (monto ≤ usd 100)
  else decide (usd 100 ≤ monto) && decide (monto ≤ usd 500)

/-- Demorarse cuesta más que negarse: la multa máxima por negar el trámite es la mínima por el
retardo. -/
theorem negar_cuesta_menos_que_demorar (a b : Centavos) (ha : multaALaJunta true a = true)
    (hb : multaALaJunta false b = true) : a ≤ b := by
  simp only [multaALaJunta, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true,
    decide_eq_true_eq] at ha hb
  exact Nat.le_trans ha.2 hb.1

end LeyesEcuador.Ninez
