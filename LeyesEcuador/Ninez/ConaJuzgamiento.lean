import LeyesEcuador.Ninez.ConaAdolescentesInfractores

/-!
# Juzgamiento de adolescentes (Código de la Niñez y Adolescencia, Arts. 334 a 368)

Autor: Daniel Sánchez

Prescripción (Art. 334-A), investigación e instrucción (Arts. 342 a 344), las salidas antes del
juicio (Arts. 345 a 352), las audiencias (Arts. 346, 354 y 357), qué juez puede sentenciar
(Sentencia 9-17-CN/19), el cómputo de la medida (Art. 363-B) y las contravenciones (Art. 368).

Lean prueba que los tiempos de investigación e instrucción de un adolescente nunca pasan de los de
un adulto en el COIP.
-/

namespace LeyesEcuador.Ninez

open COIP (anios meses)

/-! ## Art. 334-A: prescripción -/

/-- Art. 334-A: "El ejercicio de la acción en los casos de delitos prescribirá en tres años y las
contravenciones en treinta días desde su cometimiento." En días. -/
def prescripcionDeLaAccion : COIP.Infraccion → Nat
  | .delito => anios 3
  | .contravencion => 30

/-- Las medidas "prescribirán en el mismo tiempo de su imposición." Art. 334-A: "En ningún caso será
menor de seis meses desde el día en que se ejecutorió la sentencia." -/
def prescripcionDeLaMedida (duracionDias : Nat) : Nat := max duracionDias (meses 6)

/-- El plazo de prescripción de la acción contra un adolescente es siempre menor que el de la acción
pública contra un adulto (COIP, Art. 417). -/
theorem prescribe_antes_que_para_adultos (i : COIP.Infraccion) (iniciado : Bool) (pena : Nat) (org : Bool) :
    prescripcionDeLaAccion i < COIP.plazoPrescripcionAccion i .publica iniciado pena org := by
  cases i <;> cases iniciado <;>
    simp only [prescripcionDeLaAccion, COIP.plazoPrescripcionAccion, anios, meses] <;> omega

/-! ## Arts. 342 a 344: investigación e instrucción -/

/-- Art. 342: la investigación previa "no excederá de cuatro meses en los delitos sancionados con
pena privativa de libertad de hasta cinco años, ni de ocho meses en aquellos sancionados con pena
superior a cinco años." En días. -/
def plazoInvestigacionPreviaAdolescente (penaMaximaDias : Nat) : Nat :=
  if penaMaximaDias ≤ anios 5 then meses 4 else meses 8

/-- Es más corta que la de los adultos (COIP, Art. 585), sea cual sea la pena. -/
theorem investigacion_mas_corta_que_la_de_adultos (p : Nat) :
    ∃ d, COIP.plazoInvestigacionPrevia p false = some d ∧ plazoInvestigacionPreviaAdolescente p < d := by
  unfold COIP.plazoInvestigacionPrevia plazoInvestigacionPreviaAdolescente
  by_cases h : p ≤ anios 5
  · exact ⟨anios 1, by simp [h], by rw [ite_eq_left h]; decide⟩
  · exact ⟨anios 2, by simp [h], by rw [ite_eq_right h]; decide⟩

/-- Art. 342: vencido el plazo, "el fiscal, en el plazo de diez días, ejercerá la acción penal o
archivará la causa". Último día para decidir, contado desde el inicio de la investigación. -/
def ultimoDiaParaDecidir (penaMaximaDias : Nat) : Nat := plazoInvestigacionPreviaAdolescente penaMaximaDias + 10

/-- Art. 342-A: en flagrancia la audiencia se realiza "dentro de las veinticuatro horas desde que
tuvo lugar la aprehensión". -/
def audienciaDeFlagranciaATiempo (horas : Nat) : Bool := decide (horas ≤ 24)

theorem flagrancia_como_coip (h : Nat) :
    audienciaDeFlagranciaATiempo h = COIP.audienciaDeFlagranciaATiempo h := rfl

/-- Art. 343: "La etapa de instrucción durará cuarenta y cinco días improrrogables". "En caso de
delito flagrante, la instrucción no excederá de treinta días." Con una vinculación, "se mantendrá
abierta por un plazo adicional de veinte días, por una sola vez, contados a partir de la audiencia
de vinculación". `vinculacion` es el día de esa audiencia, si la hubo a tiempo. -/
def finDeLaInstruccion (flagrante : Bool) (vinculacion : Option Nat) : Nat :=
  let base := if flagrante then 30 else 45
  match vinculacion with
  | none => base
  | some d => if d ≤ base then max base (d + 20) else base

example : finDeLaInstruccion false none = 45 ∧ finDeLaInstruccion false (some 40) = 60 ∧
    finDeLaInstruccion false (some 10) = 45 ∧ finDeLaInstruccion true (some 30) = 50 ∧
    finDeLaInstruccion true (some 31) = 30 := by decide

/-- Con vinculación, la instrucción nunca pasa de sesenta y cinco días, y de cincuenta si es
flagrante. -/
theorem instruccion_tope (f : Bool) (v : Option Nat) :
    finDeLaInstruccion f v ≤ if f then 50 else 65 := by
  cases v with
  | none => cases f <;> simp [finDeLaInstruccion]
  | some d =>
    simp only [finDeLaInstruccion]
    cases f <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;> omega

/-- El tope está por debajo del de los adultos (COIP, Art. 592). -/
theorem instruccion_mas_corta_que_la_de_adultos (v : Option Nat) :
    finDeLaInstruccion false v < COIP.topeInstruccion .ordinaria ∧
      finDeLaInstruccion true v < COIP.topeInstruccion .flagrante := by
  have h1 := instruccion_tope false v
  have h2 := instruccion_tope true v
  simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2
  simp only [COIP.topeInstruccion]
  omega

/-- Art. 344: el dictamen abstentivo se emite "en un plazo máximo de cinco días". -/
def dictamenAbstentivoATiempo (dias : Nat) : Bool := decide (dias ≤ 5)

/-! ## Arts. 345 a 352: salidas antes del juicio -/

/-- Formas de terminar el proceso antes de la sentencia. -/
inductive SalidaAnticipada where
  | conciliacion
  | mediacion
  | suspensionAPrueba
  | remisionConAutorizacionJudicial
  | remisionFiscal
  deriving Repr, DecidableEq

/-- Pena máxima, en años, que admite cada salida. Arts. 345 y 347: conciliación "siempre que el
delito sea sancionado con penas privativas de libertad de hasta diez años." Art. 348-A: la mediación
"Procederá en los mismos casos de la conciliación." Art. 349: suspensión a prueba en "delitos
sancionados con pena privativa de libertad de hasta diez años." Art. 351: remisión judicial con
penas "de hasta cinco años". Art. 352: remisión fiscal con pena "de hasta dos años". -/
def penaMaximaQueAdmite : SalidaAnticipada → Nat
  | .conciliacion | .mediacion | .suspensionAPrueba => 10
  | .remisionConAutorizacionJudicial => 5
  | .remisionFiscal => 2

/-- Lo que hace falta además de la pena. -/
structure CondicionesDeSalida where
  consienteElAdolescente : Bool
  aceptaLaVictima : Bool
  /-- "una medida socio educativa o remisión anterior por un delito de igual o mayor gravedad" (Art.
  351). -/
  medidaORemisionAnteriorIgualOMasGrave : Bool
  victimaReparada : Bool
  deriving Repr

/-- Art. 348-C: la mediación pide el consentimiento libre de la víctima "y la aceptación expresa,
libre y voluntaria del adolescente." Art. 348: "Si una o más de las víctimas no aceptan la
conciliación, continuará el enjuiciamiento". Art. 351: que "no se le haya impuesto una medida socio
educativa o remisión anterior por un delito de igual o mayor gravedad." Art. 352: la remisión fiscal
procede "si se ha remediado a la víctima los perjuicios resultantes de la infracción". -/
def salidaProcede (s : SalidaAnticipada) (penaMaximaDias : Nat) (c : CondicionesDeSalida) : Bool :=
  decide (penaMaximaDias ≤ anios (penaMaximaQueAdmite s)) &&
    match s with
    | .conciliacion | .mediacion => c.consienteElAdolescente && c.aceptaLaVictima
    | .suspensionAPrueba => c.consienteElAdolescente
    | .remisionConAutorizacionJudicial =>
      c.consienteElAdolescente && !c.medidaORemisionAnteriorIgualOMasGrave
    | .remisionFiscal => c.victimaReparada

/-- Con pena de más de diez años el caso llega siempre a juicio o a sobreseimiento. -/
theorem pena_mayor_a_diez_anios_sin_salida (s : SalidaAnticipada) {p : Nat} (c : CondicionesDeSalida)
    (h : anios 10 < p) : salidaProcede s p c = false := by
  have : ¬ p ≤ anios (penaMaximaQueAdmite s) := by
    cases s <;> simp only [penaMaximaQueAdmite, anios] at * <;> omega
  simp [salidaProcede, this]

/-- Un robo con pena máxima de siete años admite conciliar, pero no la remisión. -/
example :
    salidaProcede .conciliacion (anios 7) ⟨true, true, false, true⟩ = true ∧
    salidaProcede .remisionConAutorizacionJudicial (anios 7) ⟨true, true, false, true⟩ = false := by
  decide

/-- Art. 349-A, numeral 4: las obligaciones "no pueden ser inferiores a la cuarta parte del tiempo
de la posible medida a aplicarse en caso de encontrarse responsable del delito y nunca será mayor a
la tercera parte de la misma." -/
def plazoDePruebaValido (medidaPosibleDias pruebaDias : Nat) : Bool :=
  decide (medidaPosibleDias ≤ 4 * pruebaDias) && decide (3 * pruebaDias ≤ medidaPosibleDias)

/-- Para una medida posible de un año (360 días), la prueba dura de 90 a 120 días. -/
example : plazoDePruebaValido 360 90 = true ∧ plazoDePruebaValido 360 89 = false ∧
    plazoDePruebaValido 360 120 = true ∧ plazoDePruebaValido 360 121 = false := by decide

/-! ## Arts. 346, 354, 356 y 357: audiencias -/

/-- Art. 346: la audiencia de conciliación se realiza "máximo a los diez días de recibida la
solicitud". -/
def audienciaDeConciliacionATiempo (dias : Nat) : Bool := decide (dias ≤ 10)

/-- Art. 354: la audiencia de evaluación se realiza "dentro de un plazo mínimo de seis y máximo de
diez días contados desde la fecha de la solicitud." -/
def audienciaDeEvaluacionATiempo (dias : Nat) : Bool := decide (6 ≤ dias) && decide (dias ≤ 10)

/-- Art. 357: la audiencia de juicio se lleva a cabo "dentro de un plazo no menor de diez ni mayor
de quince días contados desde la fecha del anuncio." -/
def audienciaDeJuicioATiempo (dias : Nat) : Bool := decide (10 ≤ dias) && decide (dias ≤ 15)

/-- Las dos audiencias tienen un mínimo, para preparar la defensa: adelantarse también es incumplir.
-/
example : audienciaDeEvaluacionATiempo 5 = false ∧ audienciaDeJuicioATiempo 9 = false := by decide

/-- El día en que empieza el juicio de quien estuvo internado desde los cargos, con todos los plazos
al máximo y sin flagrancia ni vinculación: 45 de instrucción, 10 hasta la evaluación y 15 hasta el
juicio, sin días perdidos entre un paso y otro. Cabe en los 90 días del Art. 331. -/
theorem juicio_antes_de_los_noventa_dias :
    finDeLaInstruccion false none + 10 + 15 = 70 ∧ internamientoPreventivoVigente 70 = true := by decide

/-- Con una vinculación en el día 45 el máximo sube a 90 días justos y no deja margen. -/
theorem juicio_con_vinculacion :
    finDeLaInstruccion false (some 45) + 10 + 15 = 90 := by decide

/-- Art. 356, numeral 7: "dentro de las cuarenta y ocho horas la resolución anunciada será remitida
por escrito y motivada." -/
def resolucionEscritaATiempo (horas : Nat) : Bool := decide (horas ≤ 48)

/-- Art. 357 y Sentencia 9-17-CN/19: para que el juez sea imparcial, quien tramitó la instrucción o
la etapa de evaluación y preparatoria no sustancia el juicio ni dicta la sentencia. -/
def puedeSustanciarElJuicio (tramitoLaInstruccion tramitoLaEvaluacion : Bool) : Bool :=
  !tramitoLaInstruccion && !tramitoLaEvaluacion

/-! ## Arts. 361 a 368: sentencia, apelación y contravenciones -/

/-- Art. 361: la sentencia se notifica "dentro del plazo de tres días posteriores a la finalización
de la audiencia de juicio." -/
def notificacionDeLaSentenciaATiempo (dias : Nat) : Bool := decide (dias ≤ 3)

/-- Art. 363-B: "El tiempo que dure el internamiento preventivo se computará a la medida
socioeducativa." Si se agota, el juez la declara extinguida. Días que faltan. -/
def diasQueFaltan (medidaDias internamientoPreventivoDias : Nat) : Nat := medidaDias - internamientoPreventivoDias

/-- La medida queda extinguida exactamente cuando el internamiento preventivo la cubrió. -/
theorem extinguida_iff (m i : Nat) : diasQueFaltan m i = 0 ↔ m ≤ i := by
  simp only [diasQueFaltan]
  omega

/-- Art. 363-C: "Ninguna adolescente embarazada, cualquiera que sea su período de gestación, podrá
ser privada de su libertad ni ser notificada con sentencia, sino noventa días después del parto."
Tampoco se aplican medidas privativas a quien tenga "discapacidad total permanente que limite su
desempeño." -/
def cabeMedidaPrivativa (embarazada : Bool) (diasDesdeElParto : Option Nat) (discapacidadTotalPermanente : Bool) :
    Bool :=
  !embarazada && !discapacidadTotalPermanente &&
    match diasDesdeElParto with
    | none => true
    | some d => decide (90 < d)

/-- Sin la ampliación del Art. 23 por discapacidad grave del hijo, mientras ese artículo sustituye la
privación de libertad el Art. 363-C tampoco la permite. -/
theorem maternidad_como_art23 (d : Nat) (h : privacionDeLibertadSustituida (some d) false 0 = true) :
    cabeMedidaPrivativa false (some d) false = false := by
  simp only [privacionDeLibertadSustituida, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
  have : ¬ 90 < d := by omega
  simp [cabeMedidaPrivativa, this]

/-- La ampliación del Art. 23 no tiene equivalente en el Art. 363-C: con sesenta días más, en el día
120 el Art. 363-C ya no impide la medida, pero el Art. 23 todavía la sustituye. -/
example : cabeMedidaPrivativa false (some 120) false = true ∧
    privacionDeLibertadSustituida (some 120) true 60 = true := by decide

/-- Art. 365: la tramitación "no podrá exceder de cuarenta y cinco días, contados desde el ingreso
de la causa a la respectiva Sala." -/
def apelacionATiempo (dias : Nat) : Bool := decide (dias ≤ 45)

/-- Art. 368: "El juzgamiento no podrá exceder de diez días contados desde la comisión de la
contravención." -/
def contravencionJuzgadaATiempo (dias : Nat) : Bool := decide (dias ≤ 10)

/-- Diez días para juzgar caben en los treinta en que prescribe una contravención. -/
theorem contravencion_no_prescribe_si_se_juzga {d : Nat} (h : contravencionJuzgadaATiempo d = true) :
    d < prescripcionDeLaAccion .contravencion := by
  simp only [contravencionJuzgadaATiempo, decide_eq_true_eq] at h
  simp only [prescripcionDeLaAccion]
  omega

end LeyesEcuador.Ninez
