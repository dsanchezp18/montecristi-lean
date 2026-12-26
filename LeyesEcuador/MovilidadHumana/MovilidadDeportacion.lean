import LeyesEcuador.COIP.COIPAgravantesOportunidad
import LeyesEcuador.MovilidadHumana.MovilidadInadmision

/-!
# Deportación (Ley Orgánica de Movilidad Humana, Arts. 141 y 142 a 145A)

Autor: Daniel Sánchez

Las once causales de deportación, a quién no se aplican, cuándo no puede empezar el procedimiento, cuánto dura la
prohibición de volver y cuándo prescribe una deportación que no se ejecuta.

La sentencia 13-17-IN/24 declaró constitucional el Art. 143 con una condición: las causales 1 a 6 y 8 no se aplican a
personas refugiadas, solicitantes de refugio ni con necesidad de protección internacional. La ley del R.O.-7S. 151,
24-X-2025, agregó al Art. 143A una lista de delitos que quitan la protección (I-3121).

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Art. 143: causales -/

/-- Las diez causales del Art. 143, en su orden. El numeral 11 no describe una conducta: remite al Art. 141B y está en
`MovilidadExpulsion`. -/
inductive CausalDeDeportacion where
  | ingresoNoAutorizado | documentoFraudulento | noIniciaRegularizacion | reincideEnFaltas | visaRevocada
  | incumpleSalidaVoluntaria | amenaza | condenaPenal | contravencionContraLaPaz | inadmitidaQueIncumple
  deriving DecidableEq, Repr

/-- El numeral de cada causal. -/
def CausalDeDeportacion.numeral : CausalDeDeportacion → Nat
  | .ingresoNoAutorizado => 1 | .documentoFraudulento => 2 | .noIniciaRegularizacion => 3 | .reincideEnFaltas => 4
  | .visaRevocada => 5 | .incumpleSalidaVoluntaria => 6 | .amenaza => 7 | .condenaPenal => 8
  | .contravencionContraLaPaz => 9 | .inadmitidaQueIncumple => 10

/-- Art. 141: la persona deportada "no podrá reingresar al país por un plazo de tres años contados a partir de su salida
de Ecuador; salvo en las causales 2, 7, 8 y 9 de deportación", en las que son diez años. Art. 141: "En los casos de
deportación o expulsión por grave conmoción interna originada en el ámbito de seguridad, el plazo de prohibición de
reingreso será de cuarenta años." -/
def diasSinReingresar (c : CausalDeDeportacion) (graveConmocion : Bool) : Nat :=
  if graveConmocion then diasDeAnios 40
  else if [2, 7, 8, 9].contains c.numeral then diasDeAnios 10
  else diasDeAnios 3

/-- Toda deportación aleja más tiempo que la inadmisión (dos años), salvo la inadmisión por la causal 4 del Art. 137, que trae los
diez años de la expulsión penal. -/
theorem deportacion_aleja_mas (c : CausalDeDeportacion) (g : Bool) (i : CausalDeInadmision)
    (h : i ≠ .expulsionSinCumplir) : diasSinVolver i < diasSinReingresar c g := by
  have hi : diasSinVolver i ≤ 730 := by cases i <;> first | contradiction | decide
  have hc : 1095 ≤ diasSinReingresar c g := by cases c <;> cases g <;> decide
  omega

/-- Con la causal 4, la inadmisión aleja más que una deportación de tres años. -/
example : diasSinReingresar .visaRevocada false < diasSinVolver .expulsionSinCumplir := by decide

/-- La amenaza para la seguridad pesa distinto en la frontera y dentro del país: dos años si se inadmite por la causal 7 del
Art. 137 y diez si se deporta por la causal 7 del Art. 143. -/
theorem amenaza_en_frontera_y_adentro :
    diasSinVolver .amenaza = diasDeAnios 2 ∧ diasSinReingresar .amenaza false = diasDeAnios 10 := by decide

/-! ## Arts. 143 y 143A: a quién no se deporta -/

/-- Situación de la persona frente a la deportación. -/
structure PersonaPorDeportar where
  /-- Refugiada, solicitante o con necesidad de protección internacional. -/
  proteccionInternacional : Bool := false
  proteccionHumanitaria : Bool := false
  /-- Es un peligro para la seguridad del país o tiene una condena por delito grave que amenaza a la comunidad, los casos en
  que la Convención sobre el Estatuto de los Refugiados levanta la protección. -/
  excepcionDeLaConvencion : Bool := false
  vinculoDePrimerGrado : Bool := false
  /-- Días de matrimonio o unión registrada antes de la causal. -/
  diasDeUnionAntesDeLaCausal : Option Nat := none
  /-- Alguno de los delitos o situaciones que el Art. 143A excluye. -/
  delitoOSituacionExcluida : Bool := false
  deriving DecidableEq, Repr

/-- El derecho a no ser deportada del Art. 143A, literal i), según sus palabras.

Art. 143A: protege a quien "presente necesidades de protección internacional o protección por razones humanitarias", a quien
tenga vínculos familiares "dentro del primer grado de consanguinidad" con personas ecuatorianas o residentes, y a quien se
casó o registró una unión de hecho "al menos dos años anteriores al cometimiento de la causal".

Art. 143A: "Lo dispuesto en el presente literal no será aplicable en los casos de delitos contra la seguridad del Estado, el
orden público, la vida, la integridad personal" y los demás que enumera. Tampoco "cuando existan amenazas o riesgos que
comprometan la estructura, estabilidad o funcionamiento del Estado, debidamente determinadas por la autoridad competente".
Es la misma regla del Art. 61 del Código Orgánico Integral Penal para la expulsión, así que se usa su definición. -/
def protegidaPorArt143A (p : PersonaPorDeportar) : Bool :=
  COIP.expulsionExceptuada (p.proteccionInternacional || p.proteccionHumanitaria) p.vinculoDePrimerGrado
    p.diasDeUnionAntesDeLaCausal p.delitoOSituacionExcluida

/-- Causales que la sentencia 13-17-IN/24 no deja aplicar a quien tiene protección internacional, fuera de los casos de la
Convención: 1, 2, 3, 4, 5, 6 y 8 del Art. 143. -/
def causalVedadaPorSentencia (p : PersonaPorDeportar) (c : CausalDeDeportacion) : Bool :=
  p.proteccionInternacional && !p.excepcionDeLaConvencion && [1, 2, 3, 4, 5, 6, 8].contains c.numeral

/-- La causal 7 del Art. 143, "Sea considerada una amenaza o riesgo para la seguridad pública y estructura de Estado", ya es una
de las situaciones que el Art. 143A excluye. -/
def conSituacionDeLaCausal (p : PersonaPorDeportar) (c : CausalDeDeportacion) : PersonaPorDeportar :=
  { p with delitoOSituacionExcluida := p.delitoOSituacionExcluida || c == .amenaza }

/-- Si se puede deportar a la persona por esa causal: ni la protege el Art. 143A ni lo impide la sentencia (I-3121). La causal 1
del Art. 143 trae su propia excepción: ingresar "por un lugar no autorizado, salvo las personas sujetas a protección
internacional". -/
def deportable (p : PersonaPorDeportar) (c : CausalDeDeportacion) : Bool :=
  !protegidaPorArt143A (conSituacionDeLaCausal p c) && !causalVedadaPorSentencia p c &&
    !(c == .ingresoNoAutorizado && p.proteccionInternacional)

/-- La sentencia agrega protección al texto: a una persona refugiada con condena por un delito de la lista del Art. 143A, que
no es de los casos de la Convención, el Art. 143A ya no la protege y la sentencia sí. -/
theorem sentencia_protege_mas :
    protegidaPorArt143A { proteccionInternacional := true, delitoOSituacionExcluida := true } = false ∧
      deportable { proteccionInternacional := true, delitoOSituacionExcluida := true } .condenaPenal = false := by
  decide

/-- Sin delito ni situación excluida, ninguna causal distinta de la amenaza permite deportar a quien necesita protección
internacional. -/
theorem protegida_sin_delito (c : CausalDeDeportacion) (p : PersonaPorDeportar) (hc : c ≠ .amenaza)
    (h : p.proteccionInternacional = true) (hd : p.delitoOSituacionExcluida = false) : deportable p c = false := by
  have ha : (c == .amenaza) = false := by simpa using hc
  simp [deportable, conSituacionDeLaCausal, protegidaPorArt143A, COIP.expulsionExceptuada, h, hd, ha]

/-- La amenaza determinada levanta la protección del Art. 143A, y la sentencia no cubre la causal 7. -/
example : deportable { proteccionInternacional := true } .amenaza = true ∧
    deportable { vinculoDePrimerGrado := true } .amenaza = true ∧
    deportable { vinculoDePrimerGrado := true } .condenaPenal = false := by decide

/-- Una unión de dos años exactos protege; un día menos, no. -/
example : deportable { diasDeUnionAntesDeLaCausal := some 730 } .visaRevocada = false ∧
    deportable { diasDeUnionAntesDeLaCausal := some 729 } .visaRevocada = true ∧
    deportable { vinculoDePrimerGrado := true } .reincideEnFaltas = false := by decide

/-! ## Arts. 143 y 144: cuándo empieza el procedimiento -/

/-- Momento del procedimiento. -/
structure Inicio where
  causal : CausalDeDeportacion
  penaCumplida : Bool := true
  /-- Pidió antes el cambio de su condición migratoria y no se ha resuelto. -/
  cambioDeCondicionEnTramite : Bool := false
  graveConmocion : Bool := false
  /-- Hay una amenaza o riesgo para la seguridad aunque se deporte por otra causal. -/
  amenazaODeSeguridad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 143: "En el caso de las causales números 8 y 9 del presente artículo, el proceso de deportación iniciará
inmediatamente después del cumplimiento de la pena que se haya impuesto."

Art. 144: no puede iniciarse contra "los extranjeros que han iniciado, con anterioridad, el procedimiento para el cambio de su
condición migratoria, hasta que se resuelva tal solicitud". Eso no vale en grave conmoción interna ni ante una amenaza para la
seguridad interna, que es también la causal 7. -/
def puedeIniciar (i : Inicio) : Bool :=
  (![8, 9].contains i.causal.numeral || i.penaCumplida || i.graveConmocion) &&
    (!i.cambioDeCondicionEnTramite || i.graveConmocion || i.amenazaODeSeguridad || i.causal == .amenaza)

/-- Pedir a tiempo el cambio de condición detiene la deportación por no regularizarse. -/
example : puedeIniciar { causal := .noIniciaRegularizacion, cambioDeCondicionEnTramite := true } = false ∧
    puedeIniciar { causal := .amenaza, cambioDeCondicionEnTramite := true } = true ∧
    puedeIniciar { causal := .condenaPenal, penaCumplida := false } = false := by decide

/-! ## Art. 142: salida voluntaria -/

/-- Cómo terminó la notificación de salida. -/
inductive Salida where
  | saleEl (dia : Nat)
  | noSale
  deriving DecidableEq, Repr

/-- Días que la persona no puede volver. Art. 142: a quien no regularizó su situación se le notifica "la obligación de salir
del país en un plazo de treinta días". Art. 142: "En caso de que la persona extranjera salga del país luego del tiempo
establecido, no podrá retornar al Ecuador por un plazo de dos años contados a partir de la fecha de su salida." Quien no sale
se deporta por la causal 6 del Art. 143. -/
def consecuenciaDeLaNotificacion : Salida → Nat
  | .saleEl d => if d ≤ 30 then 0 else diasDeAnios 2
  | .noSale => diasSinReingresar .incumpleSalidaVoluntaria false

/-- Salir a tiempo no tiene consecuencia; salir tarde aleja dos años, y esperar la deportación, tres. -/
theorem salir_a_tiempo_conviene :
    consecuenciaDeLaNotificacion (.saleEl 30) = 0 ∧ consecuenciaDeLaNotificacion (.saleEl 31) = 730 ∧
      consecuenciaDeLaNotificacion .noSale = 1095 := by decide

/-- El Art. 140 exceptúa de su prohibición a la causal 15 del Art. 137 (salir después de los treinta días), pero la misma
persona tiene los dos años del Art. 142. Rigen los dos años (I-3119). -/
theorem causal_15_y_salida_tardia :
    diasSinVolver .salioTrasElPlazoVoluntario = 0 ∧ consecuenciaDeLaNotificacion (.saleEl 31) = diasDeAnios 2 := by
  decide

/-! ## Arts. 145 y 145A: ejecución -/

/-- Art. 145: medidas para asegurar la presencia de la persona: presentación periódica, limitación de residencia y tránsito y
"el pago, en garantía, de una remuneración básica unificada". Si las incumple, "dispondrá la deportación inmediata de la persona
extranjera". -/
def deportacionInmediata (medidasImpuestas medidasIncumplidas : Bool) : Bool := medidasImpuestas && medidasIncumplidas

/-- Art. 145A: las resoluciones "se ejecutarán en el plazo máximo de doce" meses desde que el acto causó estado. "Pasado este
tiempo sin que la deportación se haya ejecutado, la misma prescribirá". Doce meses son 365 días (I-3101). -/
def deportacionPrescrita (diasDesdeLaFirmeza : Nat) (ejecutada : Bool) : Bool :=
  !ejecutada && decide (365 < diasDesdeLaFirmeza)

/-- La prescripción de la deportación no pregunta de quién fue la culpa; la de la inadmisión (Art. 138B) sí. -/
theorem prescripcion_sin_culpa :
    deportacionPrescrita 366 false = true ∧ destinoDeLaInadmision 366 true = .deportacion := by decide

end LeyesEcuador.MovilidadHumana
