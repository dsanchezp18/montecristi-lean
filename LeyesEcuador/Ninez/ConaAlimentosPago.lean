import LeyesEcuador.COGEP.Apremios
import LeyesEcuador.Ninez.ConaAlimentosTitulares

/-!
# Monto, pago y mora de los alimentos (Código de la Niñez y Adolescencia, innumerados 3 y 14 a 44)

Autor: Daniel Sánchez

El monto mínimo y la indexación (innumerados 15 y 43), los cinco primeros días del mes (14), las dos
pensiones adicionales y las utilidades (16), la obligación del empleador que retiene (18), lo que
pasa al deber dos pensiones (20, 21, 24 y 25), la mora (28 y 31), la caducidad (32) y la sanción a
los jueces (44).

Lean prueba que un año trae catorce pensiones en los dos regímenes educativos y que a la segunda
pensión impaga se abren también las puertas del apremio del Art. 137 del COGEP.
-/

namespace LeyesEcuador.Ninez

/-! ## innumerado-tras-125-3: compensación -/

/-- innumerado-tras-125-3: el derecho "no admite compensación ni reembolso de lo pagado, salvo las
pensiones de alimentos que han sido fijadas con anterioridad y no hayan sido pagadas y de madres que
hayan efectuado gastos prenatales que no hayan sido reconocidos con anterioridad, casos en los
cuales podrán compensarse y transmitirse a los herederos." -/
def puedeCompensarseOTransmitirse (pensionFijadaYNoPagada gastoPrenatalNoReconocido : Bool) : Bool :=
  pensionFijadaYNoPagada || gastoPrenatalNoReconocido

/-! ## innumerado-tras-125-15 e innumerado-tras-125-43: monto -/

/-- innumerado-tras-125-15, letra b): cuentan los ingresos de los alimentantes. La Sentencia
048-13-SCN-CC aclaró que para la tabla se resta al ingreso solo el aporte del trabajador a la
seguridad social. -/
def ingresoParaLaTabla (ingreso aportePersonal : Nat) : Nat := ingreso - aportePersonal

/-- innumerado-tras-125-15: "El Juez/a, en ningún caso podrá fijar un valor menor al determinado en
la Tabla de Pensiones Alimenticias Mínimas. Sin embargo podrá fijar una pensión mayor a la
establecida en la misma". El acuerdo de las partes tampoco puede ser menor. -/
def pensionValida (pension minimoDeLaTabla : Nat) : Bool := decide (minimoDeLaTabla ≤ pension)

/-- innumerado-tras-125-43: "las pensiones alimenticias que fueren inferiores serán indexadas
automáticamente sin necesidad de acción judicial de ninguna naturaleza." Pensión que rige con la
tabla de un año. -/
def pensionConTablaNueva (pension minimoNuevo : Nat) : Nat := max pension minimoNuevo

/-- La indexación automática nunca baja una pensión y siempre la deja en el mínimo o por encima. -/
theorem indexacion_sube_o_mantiene (p m : Nat) :
    p ≤ pensionConTablaNueva p m ∧ pensionValida (pensionConTablaNueva p m) m = true := by
  exact ⟨Nat.le_max_left p m, decide_eq_true (Nat.le_max_right p m)⟩

/-- innumerado-tras-125-15: "Las pensiones establecidas en la tabla serán automáticamente indexadas
dentro de los quince primeros días del mes de enero de cada año". El innumerado 43 da hasta el 31 de
enero para publicar la tabla: son dos fechas para dos actos (I-1914). -/
def indexadaATiempo (diaDeEnero : Nat) : Bool := decide (diaDeEnero ≤ 15)
def tablaPublicadaATiempo (diaDeEnero : Nat) : Bool := decide (diaDeEnero ≤ 31)

/-! ## innumerado-tras-125-14 e innumerado-tras-125-16: pagos del año -/

/-- innumerado-tras-125-14: la pensión se deposita "por mensualidades anticipadas, dentro de los
cinco primeros días de cada mes". -/
def pensionPagadaATiempo (diaDelMes : Nat) : Bool := decide (diaDelMes ≤ 5)

example : pensionPagadaATiempo 5 = true ∧ pensionPagadaATiempo 6 = false := by decide

/-- Régimen educativo de la provincia. -/
inductive RegimenEducativo where
  | sierra
  | costaYGalapagos
  deriving Repr, DecidableEq

/-- innumerado-tras-125-16, numeral 2: "Dos pensiones alimenticias adicionales que se pagarán en los
meses de septiembre y diciembre de cada año para las provincias del régimen educativo de la Sierra y
en los meses de abril y diciembre para las provincias del régimen educativo de la Costa y
Galápagos." Los meses van de 1 a 12. -/
def mesesConPensionAdicional : RegimenEducativo → List Nat
  | .sierra => [9, 12]
  | .costaYGalapagos => [4, 12]

/-- Pensiones que vencen en un mes. -/
def pensionesDelMes (r : RegimenEducativo) (mes : Nat) : Nat :=
  if (mesesConPensionAdicional r).contains mes then 2 else 1

/-- Lo que se debe en un año completo, en pensiones. -/
def pensionesDelAnio (r : RegimenEducativo) : Nat :=
  ((List.range 12).map (fun i => pensionesDelMes r (i + 1))).sum

/-- Un año tiene catorce pensiones, con el régimen de la Sierra o con el de la Costa y Galápagos. -/
theorem catorce_pensiones_al_anio (r : RegimenEducativo) : pensionesDelAnio r = 14 := by
  cases r <;> decide

/-- Los dos regímenes pagan lo mismo en el año, pero no mes a mes. -/
example : pensionesDelMes .sierra 4 = 1 ∧ pensionesDelMes .costaYGalapagos 4 = 2 := by decide

/-- innumerado-tras-125-16, numeral 3: "El 5% del monto de las utilidades legales recibidas por el
prestador de alimentos por cargas familiares, que deberá prorratearse entre todos quienes tengan
derecho a pensión de alimentos". Se lee como la parte de utilidades que el trabajador recibe por
cargas, que es ese 5 % en el Art. 97 del Código del Trabajo (I-1915). Cuota de cada beneficiario, en
centavos y hacia abajo. -/
def cuotaDeUtilidades (recibidoPorCargas beneficiarios : Nat) : Nat := recibidoPorCargas / beneficiarios

/-- El prorrateo nunca reparte más de lo recibido. -/
theorem prorrateo_no_excede (u n : Nat) : n * cuotaDeUtilidades u n ≤ u :=
  Nat.mul_div_le u n

/-! ## innumerado-tras-125-18: quien retiene y deposita -/

/-- Quien debe retener la pensión de la remuneración u otros ingresos. -/
inductive Pagador where
  | privado
  | publico
  deriving Repr, DecidableEq

/-- Días en que cabe un término de cuarenta y ocho horas. -/
def diasDelTerminoDelPagador : Nat := 48 / 24

/-- innumerado-tras-125-18: la entidad debe "depositar la pensión fijada dentro del término de 48
horas, contadas desde el momento en que recibió la notificación del Juez/a". Es un término, así que
corre en días hábiles: dos (I-1916). -/
def depositoDelPagadorATiempo (cal : COGEP.Calendario) (notificacion deposito : Nat) : Bool :=
  COGEP.enTermino cal diasDelTerminoDelPagador notificacion deposito

/-- Notificada el viernes (día 4), deposita a tiempo hasta el martes (día 8). Si corriera en días de
calendario, vencería el domingo. -/
example : depositoDelPagadorATiempo (COGEP.semanaHabil []) 4 8 = true ∧
    depositoDelPagadorATiempo (COGEP.semanaHabil []) 4 9 = false ∧
    COGEP.enPlazo diasDelTerminoDelPagador 4 8 = false := by decide

/-- innumerado-tras-125-18: "multa equivalente al doble del valor de la prestación fijada por el
Juez/a y en caso de reincidencia con multa equivalente al triple". "Si la entidad es de carácter
público, se sancionará al funcionario o funcionaria responsable, con el valor de la multa antes
señalada y en caso de reincidencia, con la destitución del cargo, previo el sumario administrativo
correspondiente." La reincidencia en lo público destituye y no agrega multa (I-1917). -/
def sancionDelPagador (p : Pagador) (reincide : Bool) (pension : Nat) : Nat × Bool :=
  match p, reincide with
  | _, false => (2 * pension, false)
  | .privado, true => (3 * pension, false)
  | .publico, true => (0, true)

example : sancionDelPagador .privado false 20000 = (40000, false) ∧
    sancionDelPagador .privado true 20000 = (60000, false) ∧
    sancionDelPagador .publico true 20000 = (0, true) := by decide

/-! ## innumerado-tras-125-20, innumerado-tras-125-21 e innumerado-tras-125-28: mora -/

/-- innumerado-tras-125-20: "En caso de incumplimiento en el pago de dos o más pensiones
alimenticias sean o no sucesivas, el Juez/a dispondrá la prohibición de salida del país del deudor/a
y su incorporación en el registro de deudores". innumerado-tras-125-21: quien adeude dos o más
"mientras no cancele las obligaciones vencidas quedará inhabilitado". Se entra con dos pensiones
impagas y se sale al no deber ninguna: `yaInscrito` dice si el deudor llegó antes a deber dos y no ha
cancelado todo desde entonces. -/
def deudorRegistrado (yaInscrito : Bool) (pensionesImpagas : Nat) : Bool :=
  decide (2 ≤ pensionesImpagas) || (yaInscrito && decide (0 < pensionesImpagas))

/-- Para quien no estaba inscrito, el mismo número de pensiones permite pedir la audiencia de apremio
del Art. 137 del COGEP. -/
theorem registro_y_apremio_con_dos_pensiones (n : Nat) :
    deudorRegistrado false n = COGEP.procedeAudienciaDeApremio n true := by
  simp [deudorRegistrado, COGEP.procedeAudienciaDeApremio]

/-- innumerado-tras-125-20: "Una vez cancelada la obligación el juez dispondrá tanto al Consejo de
la Judicatura como a la Superintendencia de Bancos la eliminación del registro." -/
theorem al_pagar_sale_del_registro (yaInscrito : Bool) : deudorRegistrado yaInscrito 0 = false := by
  cases yaInscrito <;> rfl

/-- Lo que el deudor inscrito no puede hacer. -/
inductive ActoDelDeudor where
  | serCandidato
  | ocuparCargoPublico
  | enajenarBienes (paraPagarAlimentos conAutorizacionJudicial : Bool)
  | garantiaPrendariaOHipotecaria
  | otro
  deriving Repr, DecidableEq

/-- innumerado-tras-125-21: el progenitor que adeuda dos o más pensiones no puede "Ser candidato/a a
cualquier dignidad de elección popular" ni "Enajenar bienes muebles o inmuebles, salvo que los
beneficios sean directamente para el pago de alimentos adeudados, en cuyo caso se requerirá
autorización judicial". Tampoco ocupar un cargo público ni dar garantías prendarias o hipotecarias.
-/
def puedeElDeudor (yaInscrito : Bool) (pensionesImpagas : Nat) : ActoDelDeudor → Bool
  | .otro => true
  | .enajenarBienes paraPagar autorizado =>
    !deudorRegistrado yaInscrito pensionesImpagas || (paraPagar && autorizado)
  | _ => !deudorRegistrado yaInscrito pensionesImpagas

/-- A quien nunca llegó a deber dos pensiones, una sola impaga no lo inhabilita. -/
theorem una_pension_no_inhabilita (a : ActoDelDeudor) : puedeElDeudor false 1 a = true := by
  cases a <;> simp [puedeElDeudor, deudorRegistrado]

/-- Quien debía dos y pagó una sigue inhabilitado hasta pagar la otra. -/
example : puedeElDeudor true 1 .garantiaPrendariaOHipotecaria = false ∧
    puedeElDeudor true 1 .serCandidato = false ∧
    puedeElDeudor true 0 .garantiaPrendariaOHipotecaria = true := by decide

/-- innumerado-tras-125-28: "El progenitor que se encuentre en mora en el pago de la prestación de
alimentos no podrá solicitar que se le entregue la patria potestad del hijo o hija beneficiario,
pero si podrá ejercer el derecho de visitas regulado en el presente Código." Basta una pensión en
mora. Devuelve si puede pedir la patria potestad y si puede visitar. -/
def derechosDelProgenitorEnMora (pensionesImpagas : Nat) : Bool × Bool :=
  (decide (pensionesImpagas = 0), true)

/-- La mora no quita las visitas. -/
theorem mora_no_quita_visitas (n : Nat) : (derechosDelProgenitorEnMora n).2 = true := rfl

/-! ## innumerado-tras-125-24 e innumerado-tras-125-25: medidas cautelares -/

inductive Obligado where
  | principal
  | subsidiario
  deriving Repr, DecidableEq

/-- innumerado-tras-125-25: "A petición de parte, en la primera providencia, el juez decretará sin
notificación previa, la prohibición de ausentarse del territorio nacional". La Sentencia
012-17-SIN-CC la limita a los obligados principales: los abuelos, hermanos y tíos no quedan
impedidos de salir. -/
def prohibicionDeSalida (o : Obligado) (peticionDeParte : Bool) : Bool :=
  decide (o = .principal) && peticionDeParte

/-- innumerado-tras-125-24: las medidas reales "se impondrán a los obligados subsidiarios siempre
que hayan sido legalmente citados con la demanda y bajo prevenciones de ley." -/
def medidaRealContraSubsidiario (legalmenteCitado : Bool) : Bool := legalmenteCitado

/-- Contra un subsidiario no hay prohibición de salida ni apremio personal (COGEP, Art. 137). -/
theorem subsidiario_sin_medidas_personales (pide discapacidad : Bool) :
    prohibicionDeSalida .subsidiario pide = false ∧
      COGEP.apremioPersonalAdmisible true discapacidad = false := by
  cases pide <;> cases discapacidad <;> decide

/-! ## innumerado-tras-125-31, innumerado-tras-125-32 e innumerado-tras-125-44 -/

/-- innumerado-tras-125-31: la tasa de mora se aplica "por cada día de retraso en el pago de la
prestación de alimentos." Interés simple con la tasa anual en puntos básicos y un año de 360 días
(I-1918), hacia abajo. -/
def interesPorMora (pension tasaAnualPuntosBasicos diasDeRetraso : Nat) : Nat :=
  pension * tasaAnualPuntosBasicos * diasDeRetraso / (10000 * 360)

theorem sin_retraso_no_hay_interes (p t : Nat) : interesPorMora p t 0 = 0 := by
  simp [interesPorMora]

/-- innumerado-tras-125-32: el derecho se extingue "Por la muerte del titular del derecho", "Por la
muerte de todos los obligados al pago" y "Por haber desaparecido todas las circunstancias que
generaban el derecho al pago de alimentos según esta ley." -/
def alimentosExtinguidos (titularMurio : Bool) (obligadosMuertos : List Bool) (subsisteElDerecho : Bool) :
    Bool :=
  titularMurio || obligadosMuertos.all id || !subsisteElDerecho

/-- Mientras viva un obligado, la muerte de los demás no extingue el derecho. -/
theorem un_obligado_vivo_basta (l : List Bool) (h : false ∈ l) :
    alimentosExtinguidos false l true = false := by
  have : l.all id = false := by
    rw [List.all_eq_false]
    exact ⟨false, h, by simp⟩
  simp [alimentosExtinguidos, this]

inductive SancionAlJuez where
  | ninguna
  | suspension (minimoDias maximoDias : Nat)
  | destitucion
  deriving Repr, DecidableEq

/-- innumerado-tras-125-44: "El Consejo de la Judicatura sancionará con suspensión de 30 a 45 días a
los jueces o juezas que incumplieran los términos, plazos y montos fijados por la presente ley. En
caso de reincidencia procederá a la destitución del cargo." -/
def sancionAlJuez (incumple reincide : Bool) : SancionAlJuez :=
  match incumple, reincide with
  | false, _ => .ninguna
  | true, false => .suspension 30 45
  | true, true => .destitucion

end LeyesEcuador.Ninez
