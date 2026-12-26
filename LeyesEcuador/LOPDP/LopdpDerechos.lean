import LeyesEcuador.LOPDP.LopdpAmbito
import LeyesEcuador.LOPDP.LopdpPlazos

/-!
# Portabilidad, suspensión, decisiones automatizadas y quién ejerce los derechos (LOPDP, Arts. 17 a 21, 24 y 27)

Autor: Daniel Sánchez

Los Arts. 17 a 21 completan los derechos del titular: llevarse sus datos, suspender el tratamiento y no
quedar sometido a una decisión automatizada. El Art. 18 da diez casos en que no proceden la
rectificación, la eliminación, la oposición ni la portabilidad. Los Arts. 24 y 27 dicen quién ejerce los
derechos de un menor de edad y de una persona fallecida.

Lean prueba que ninguna excepción del Art. 18 permite negar el acceso, y que basta una de las diez para
negar los cuatro derechos que el artículo nombra. El Art. 22 (consulta gratuita al Registro Nacional) no tiene regla que
calcular.

La última sección recoge el criterio de la sentencia 171-21-JD/26 (R.O.-E.C. 372, 17-XII-2026) sobre las
causas penales que terminaron sin condena.

Las lecturas que el texto no fija son I-1814, I-1815 e I-1816 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

/-! ## Art. 18: casos en que los derechos no proceden -/

/-- Los derechos del titular, con plazo propio (Arts. 13 a 16) o sin él. -/
inductive DerechoDelTitular where
  /-- Los cuatro de los Arts. 13 a 16. -/
  | conPlazo (d : Derecho)
  /-- Art. 17. -/
  | portabilidad
  /-- Art. 19. -/
  | suspension
  /-- Art. 20. -/
  | noDecisionAutomatizada
  deriving Repr, DecidableEq

/-- Los diez casos del Art. 18. -/
inductive ExcepcionArt18 where
  /-- Art. 18, numeral 1: "Si el solicitante no es el titular de los datos personales o su representante
  legal no se encuentre debidamente acreditado". -/
  | solicitanteSinCalidad
  /-- Art. 18, numeral 2: "para el cumplimiento de una obligación legal o contractual". -/
  | obligacionLegalOContractual
  /-- Art. 18, numeral 3: "para el cumplimiento de una orden judicial, resolución o mandato motivado de
  autoridad pública competente". -/
  | ordenDeAutoridad
  /-- Art. 18, numeral 4: "para la formulación, ejercicio o defensa de reclamos o recursos". -/
  | reclamosORecursos
  /-- Art. 18, numeral 5: perjuicio a terceros, si "ello sea acreditado por el responsable de la base de
  datos al momento de dar respuesta al titular". -/
  | perjuicioATerceros (acreditadoAlResponder : Bool)
  /-- Art. 18, numeral 6: "Cuando se pueda obstaculizar actuaciones judiciales o administrativas en curso,
  debidamente notificadas". -/
  | actuacionesEnCurso (notificadas : Bool)
  /-- Art. 18, numeral 7: "para ejercer el derecho a la libertad de expresión y opinión". -/
  | libertadDeExpresion
  /-- Art. 18, numeral 8: "para proteger el interés vital del interesado o de otra persona natural". -/
  | interesVital
  /-- Art. 18, numeral 9: interés público, con "los criterios de legalidad, proporcionalidad y
  necesidad". -/
  | interesPublico (cumpleLosCriterios : Bool)
  /-- Art. 18, numeral 10: "archivo de información que constituya patrimonio del Estado, investigación
  científica, histórica o estadística". -/
  | archivoOInvestigacion
  deriving Repr, DecidableEq

/-- La excepción concurre con la condición que le pone su numeral. -/
def excepcionConcurre : ExcepcionArt18 → Bool
  | .perjuicioATerceros a => a
  | .actuacionesEnCurso n => n
  | .interesPublico c => c
  | _ => true

/-- Los derechos que el Art. 18 nombra: "rectificación, actualización, eliminación, oposición, anulación y
portabilidad". No están el acceso, la suspensión ni el derecho del Art. 20, que tiene sus propias
excepciones. Ningún artículo de la ley regula una "anulación" aparte. -/
def alcanzadoPorElArt18 : DerechoDelTitular → Bool
  | .conPlazo .rectificacion | .conPlazo .eliminacion | .conPlazo .oposicion | .portabilidad => true
  | _ => false

/-- Art. 18: "No proceden los derechos de rectificación, actualización, eliminación, oposición, anulación
y portabilidad, en los siguientes casos". -/
def negadoPorElArt18 (d : DerechoDelTitular) (es : List ExcepcionArt18) : Bool :=
  alcanzadoPorElArt18 d && es.any excepcionConcurre

/-- El acceso no se niega nunca con el Art. 18, concurra lo que concurra. -/
theorem acceso_sin_excepciones (es : List ExcepcionArt18) :
    negadoPorElArt18 (.conPlazo .acceso) es = false := rfl

/-- Una sola excepción basta para negar cualquiera de los derechos que el artículo nombra. -/
theorem una_excepcion_basta (d : DerechoDelTitular) (es : List ExcepcionArt18) (e : ExcepcionArt18)
    (hd : alcanzadoPorElArt18 d = true) (he : e ∈ es) (hc : excepcionConcurre e = true) :
    negadoPorElArt18 d es = true := by
  simp only [negadoPorElArt18, hd, Bool.true_and, List.any_eq_true]
  exact ⟨e, he, hc⟩

/-- El responsable que no acredita el perjuicio a terceros al responder no puede negarse por eso. -/
example : negadoPorElArt18 (.conPlazo .eliminacion) [.perjuicioATerceros false] = false ∧
    negadoPorElArt18 (.conPlazo .eliminacion) [.perjuicioATerceros true] = true := by decide

/-! ## Art. 17: portabilidad -/

/-- Lo que se sabe de los datos que el titular quiere llevarse. -/
structure Portabilidad where
  /-- Art. 17, numeral 1: "Que el titular haya otorgado su consentimiento para el tratamiento de sus datos
  personales para uno o varios fines específicos." -/
  consentimiento : Bool := false
  /-- Art. 17, numeral 2: "Que el tratamiento se efectúe por medios automatizados". -/
  automatizado : Bool := false
  /-- Art. 17, numeral 3: "Que se trate de un volumen relevante de datos personales". -/
  volumenRelevante : Bool := false
  /-- Art. 17, numeral 4: obligaciones y derechos "en el ámbito del derecho laboral y seguridad
  social". -/
  laboralOSeguridadSocial : Bool := false
  /-- Art. 17: "información inferida, derivada, creada, generada u obtenida a partir del análisis o
  tratamiento efectuado por el responsable". -/
  inferidaPorElResponsable : Bool := false
  deriving Repr, DecidableEq

/-- Art. 17: "es necesario que se produzca al menos una de las siguientes condiciones", y "No procederá
este derecho cuando se trate de información inferida". También valen las excepciones del Art. 18. -/
def procedePortabilidad (p : Portabilidad) (es : List ExcepcionArt18) : Bool :=
  (p.consentimiento || p.automatizado || p.volumenRelevante || p.laboralOSeguridadSocial) &&
    !p.inferidaPorElResponsable && !negadoPorElArt18 .portabilidad es

/-- Un perfil creado por la empresa no es portable, aunque los datos de los que salió sí lo sean. -/
theorem perfil_no_es_portable (p : Portabilidad) (es : List ExcepcionArt18)
    (h : p.inferidaPorElResponsable = true) : procedePortabilidad p es = false := by
  simp [procedePortabilidad, h]

/-- A quién se entregan los datos. -/
inductive Destino where
  | otroResponsable
  | titular
  deriving Repr, DecidableEq

/-- Art. 17, numeral 1: la entrega se hace entre responsables "cuando la operación sea técnicamente
posible; en caso contrario los datos deberán ser transmitidos directamente al titular." -/
def destinoDeLosDatos (tecnicamentePosible : Bool) : Destino :=
  if tecnicamentePosible then .otroResponsable else .titular

/-- Art. 17: completada la transferencia, el responsable que la hizo "procederá a su eliminación, salvo que
el titular disponga su conservación". -/
def debeEliminarTrasTransferir (titularPideConservar : Bool) : Bool := !titularPideConservar

/-! ## Art. 19: suspensión del tratamiento -/

/-- Lo que se alega para suspender. -/
structure CausaDeSuspension where
  /-- Art. 19, numeral 1: "Cuando el titular impugne la exactitud de los datos personales, mientras el
  responsable de tratamiento verifica la exactitud de los mismos". -/
  exactitudEnVerificacion : Bool := false
  /-- Art. 19, numeral 2: "El tratamiento sea ilícito". -/
  ilicito : Bool := false
  /-- Art. 19, numeral 2: el interesado "se oponga a la supresión de los datos personales y solicite en su
  lugar la limitación de su uso". -/
  prefiereLimitarASuprimir : Bool := false
  /-- Art. 19, numeral 3: "El responsable ya no necesite los datos personales para los fines del
  tratamiento". -/
  responsableYaNoLosNecesita : Bool := false
  /-- Art. 19, numeral 3: el interesado los necesita "para la formulación, el ejercicio o la defensa de
  reclamaciones". -/
  titularLosNecesitaParaReclamar : Bool := false
  /-- Art. 19, numeral 4: hubo oposición, "mientras se verifica si los motivos legítimos del responsable
  prevalecen sobre los del interesado". El numeral cita el artículo 31, que trata de datos de salud; se
  lee como el 16, que regula la oposición (I-1814). -/
  oposicionEnVerificacion : Bool := false
  deriving Repr, DecidableEq

/-- Art. 19: el titular obtiene la suspensión "cuando se cumpla alguna de las condiciones siguientes". -/
def procedeSuspension (c : CausaDeSuspension) : Bool :=
  c.exactitudEnVerificacion || (c.ilicito && c.prefiereLimitarASuprimir) ||
    (c.responsableYaNoLosNecesita && c.titularLosNecesitaParaReclamar) || c.oposicionEnVerificacion

/-- Que el tratamiento sea ilícito no basta: el titular tiene que preferir la limitación a la supresión. -/
example : procedeSuspension { ilicito := true } = false ∧
    procedeSuspension { ilicito := true, prefiereLimitarASuprimir := true } = true := by decide

/-- Art. 19: si el responsable se niega y el titular recurre ante la Autoridad, "esta suspensión se
extenderá hasta la resolución del procedimiento administrativo". -/
def suspensionSigue (causa negativa recurso hayResolucion : Bool) : Bool :=
  if negativa && recurso then !hayResolucion else causa

/-- Con recurso pendiente, la suspensión sigue aunque el responsable ya haya terminado de verificar. -/
theorem recurso_mantiene_la_suspension (causa : Bool) :
    suspensionSigue causa true true false = true := rfl

/-- Para qué se quieren usar datos suspendidos. -/
inductive UsoDuranteSuspension where
  /-- Art. 19: "para la formulación, el ejercicio o la defensa de reclamaciones". -/
  | reclamaciones
  /-- Art. 19: "con el objeto de proteger los derechos de otra persona natural o jurídica". -/
  | derechosDeOtraPersona
  /-- Art. 19: "por razones de interés pública importante". -/
  | interesPublicoImportante
  /-- Cualquier otro uso, incluido el que dio origen al tratamiento. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 19: el responsable podrá tratar los datos suspendidos "únicamente, en los siguientes
supuestos". -/
def usoPermitidoEnSuspension : UsoDuranteSuspension → Bool
  | .otro => false
  | _ => true

/-! ## Arts. 20 y 21: decisiones automatizadas -/

/-- Lo que se sabe de una decisión. -/
structure DecisionAutomatizada where
  /-- Art. 20: "basada única o parcialmente en valoraciones que sean producto de procesos automatizados,
  incluida la elaboración de perfiles". -/
  usaValoracionAutomatizada : Bool
  /-- Solo en esas valoraciones, sin intervención humana. -/
  unicamenteAutomatizada : Bool := false
  /-- Art. 20: "que produzcan efectos jurídicos en él". -/
  efectosJuridicos : Bool := false
  /-- Art. 20: "que atenten contra sus derechos y libertades fundamentales". -/
  atentaContraDerechos : Bool := false
  /-- Art. 20, numeral 1: "necesaria para la celebración o ejecución de un contrato". -/
  necesariaParaContrato : Bool := false
  /-- Art. 20, numeral 2: "autorizada por la normativa aplicable, orden judicial, resolución o mandato
  motivado de autoridad técnica competente". -/
  autorizada : Bool := false
  /-- Art. 20, numeral 2: "medidas adecuadas para salvaguardar los derechos fundamentales y libertades del
  titular". -/
  conMedidasAdecuadas : Bool := false
  /-- Art. 20, numeral 3: "Se base en el consentimiento explícito del titular." -/
  consentimientoExplicito : Bool := false
  /-- Art. 20, numeral 4: "La decisión no conlleve impactos graves o riesgos verificables para el
  titular." -/
  sinImpactosGraves : Bool := false
  deriving Repr, DecidableEq

/-- Art. 20: "No se aplicará este derecho cuando" se dé uno de los cuatro casos. La autorización del
numeral 2 vale con las medidas que el mismo numeral exige. -/
def exceptuadaDelArt20 (d : DecisionAutomatizada) : Bool :=
  d.necesariaParaContrato || (d.autorizada && d.conMedidasAdecuadas) || d.consentimientoExplicito ||
    d.sinImpactosGraves

/-- Art. 20: "El titular tiene derecho a no ser sometido a una decisión basada única o parcialmente en
valoraciones que sean producto de procesos automatizados", si tiene efectos jurídicos o atenta contra sus
derechos y no hay excepción. -/
def puedeRechazarDecision (d : DecisionAutomatizada) : Bool :=
  d.usaValoracionAutomatizada && (d.efectosJuridicos || d.atentaContraDerechos) && !exceptuadaDelArt20 d

/-- Que una persona intervenga en parte de la decisión no quita el derecho. -/
theorem intervencion_humana_parcial_no_exime (d : DecisionAutomatizada) (b : Bool) :
    puedeRechazarDecision { d with unicamenteAutomatizada := b } = puedeRechazarDecision d := rfl

/-- Una autorización legal sin medidas de salvaguarda no exceptúa. -/
example : puedeRechazarDecision
      { usaValoracionAutomatizada := true, efectosJuridicos := true, autorizada := true } = true ∧
    puedeRechazarDecision
      { usaValoracionAutomatizada := true, efectosJuridicos := true, autorizada := true,
        conMedidasAdecuadas := true } = false := by decide

/-- Art. 20: en la primera comunicación "para informar una decisión basada únicamente en valoraciones
automatizadas, este derecho le será informado explícitamente". Si la decisión es solo en parte
automatizada, el derecho existe pero el artículo no obliga a informarlo así. -/
def debeInformarElDerecho (d : DecisionAutomatizada) : Bool :=
  d.usaValoracionAutomatizada && d.unicamenteAutomatizada

/-- Art. 21: "Los adolescentes, en ejercicio progresivo de sus derechos, a partir de los 15 años, podrán
otorgar, en calidad de titulares, su consentimiento explícito". Art. 24: los "mayores de quince (15) años y
menores de dieciocho (18) años, podrán ejercitarlos de forma directa", y los "mayores de doce (12) años y
menores de quince (15) años, así como las niñas y niños, para el ejercicio de sus derechos necesitarán de
su representante legal". Desde que se cumplen los quince (I-1815). -/
def actuaPorSiMismo (edad : Nat) : Bool := decide (15 ≤ edad)

example : actuaPorSiMismo 14 = false ∧ actuaPorSiMismo 15 = true ∧ actuaPorSiMismo 18 = true := by decide

/-- Lo que justifica usar datos sensibles o de menores de edad en una valoración automatizada. -/
structure JustificacionArt21 where
  autorizaElTitular : Bool := false
  autorizaElRepresentante : Bool := false
  /-- Art. 21: "salvaguardar un interés público esencial". -/
  interesPublicoEsencial : Bool := false
  /-- Art. 21: "como mínimo satisfaga los criterios de legalidad, proporcionalidad y necesidad". -/
  legalProporcionalYNecesario : Bool := false
  /-- Art. 21: "salvaguardas específicas para proteger los derechos fundamentales de los interesados". -/
  salvaguardas : Bool := false
  deriving Repr, DecidableEq

/-- Art. 21: no se tratan esos datos "a menos que se cuente con la autorización expresa del titular o de su
representante legal", o haya un interés público esencial con sus condiciones. La autorización del propio
menor vale desde los quince años (I-1815). -/
def art21Justifica (edad : Nat) (j : JustificacionArt21) : Bool :=
  (j.autorizaElTitular && actuaPorSiMismo edad) || j.autorizaElRepresentante ||
    (j.interesPublicoEsencial && j.legalProporcionalYNecesario && j.salvaguardas)

/-- Se pueden usar estos datos en una valoración automatizada. El Art. 21 suma su requisito para "datos
sensibles o datos de niñas, niños y adolescentes" (I-1816). -/
def usableEnValoracionAutomatizada (d : TipoDato) (edad : Nat) (j : JustificacionArt21) : Bool :=
  !(esSensible d || decide (edad < 18)) || art21Justifica edad j

/-- A los catorce años la autorización propia no basta; a los quince, sí. -/
theorem autorizacion_propia_desde_los_quince (d : TipoDato) (edad : Nat) (h : edad < 18) :
    usableEnValoracionAutomatizada d edad { autorizaElTitular := true } = decide (15 ≤ edad) := by
  simp [usableEnValoracionAutomatizada, art21Justifica, actuaPorSiMismo, h]

/-! ## Art. 27: datos de personas fallecidas -/

/-- Quién pide datos de una persona fallecida. -/
inductive SolicitanteTrasFallecer where
  /-- Art. 27: "Los titulares de derechos sucesorios de las personas fallecidas". -/
  | sucesor
  /-- Art. 27: "Las personas o instituciones que la o el fallecido haya designado expresamente para
  ello". -/
  | designado (conformeALasInstrucciones : Bool)
  /-- Art. 27: "quien hubiese sido su último representante legal", si murió un menor de edad o una persona
  incapaz. -/
  | ultimoRepresentante (eraMenorOIncapaz : Bool)
  | otro
  deriving Repr, DecidableEq

/-- Quién puede pedir acceso, rectificación, actualización o eliminación. Art. 27: los sucesores, "siempre
que el titular de los datos no haya, en vida, indicado otra utilización o destino para sus datos"; los
designados, "con arreglo a las instrucciones recibidas". -/
def puedePedirDatosDelFallecido (s : SolicitanteTrasFallecer) (indicoOtroDestino : Bool) : Bool :=
  match s with
  | .sucesor => !indicoOtroDestino
  | .designado conforme => conforme
  | .ultimoRepresentante menorOIncapaz => menorOIncapaz
  | .otro => false

/-- La voluntad en vida excluye a los sucesores, no a la persona designada que sigue las
instrucciones. -/
example : puedePedirDatosDelFallecido .sucesor true = false ∧
    puedePedirDatosDelFallecido (.designado true) true = true := by decide

/-! ## Causas penales sin condena en el sistema de consulta judicial -/

/-- Lo que se sabe de una causa penal publicada con el nombre de la persona procesada. -/
structure CausaPenalPublicada where
  concluida : Bool
  condena : Bool
  titularPideOcultar : Bool
  interesPublicoPrevalente : Bool := false
  deriving Repr, DecidableEq

/-- Sentencia 171-21-JD/26, párrafo 99: si el proceso penal terminó sin condena y el titular lo pide, hay
que ocultar su nombre y su cédula en la consulta pública, salvo una razón específica de interés público
prevalente. No vale para procesos en trámite. El expediente se conserva (párrafo 103). -/
def debeOcultarNombre (c : CausaPenalPublicada) : Bool :=
  c.concluida && !c.condena && c.titularPideOcultar && !c.interesPublicoPrevalente

example : debeOcultarNombre ⟨true, false, true, false⟩ = true ∧
    debeOcultarNombre ⟨false, false, true, false⟩ = false ∧
    debeOcultarNombre ⟨true, true, true, false⟩ = false := by decide

/-- El pasado judicial es un dato sensible (Art. 4), como dice la sentencia en su párrafo 61. -/
example : esSensible .pasadoJudicial = true := rfl

end LeyesEcuador.LOPDP
