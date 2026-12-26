import LeyesEcuador.LOPDP.LopdpLegitimidad

/-!
# Entrega de datos a terceros y al exterior (LOPDP, Arts. 33 a 36 y 55 a 61)

Autor: Daniel Sánchez

Para entregar datos a un tercero hacen falta tres cosas a la vez: un fin relacionado con las funciones de
las dos partes, una base de legitimidad y el consentimiento del titular (Art. 33). El Art. 36 da seis casos
sin consentimiento, pero no quita las otras dos condiciones. Quien accede a los datos para prestar un
servicio al responsable no recibe una transferencia, pero necesita un contrato (Arts. 34 y 35).

Para enviar datos a otro país hay cinco caminos: país con nivel adecuado (Art. 56), garantías en un
instrumento vinculante (Art. 57), normas corporativas vinculantes (Art. 58), autorización de la Autoridad
(Art. 59) o uno de los once casos del Art. 60. Lean prueba que una resolución de no adecuación cierra el
primero y deja los otros cuatro como estaban.

La lectura que el texto no fija es I-1820 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

/-! ## Arts. 33 y 36: transferencia a terceros -/

/-- Los seis casos del Art. 36. Las condiciones de cada numeral entran como dato. -/
inductive SinConsentimientoArt36 where
  /-- Art. 36, numeral 1: "datos han sido recogidos de fuentes accesibles al público". -/
  | fuentesPublicas
  /-- Art. 36, numeral 2: relación jurídica aceptada; la entrega "sólo será legítima en cuanto se limite a la
  finalidad que la justifique". -/
  | relacionJuridica (limitadaALaFinalidad : Bool)
  /-- Art. 36, numeral 3: "solicitudes y órdenes amparadas en competencias atribuidas en la norma
  vigente". -/
  | autoridadCompetente
  /-- Art. 36, numeral 4: entre administraciones públicas, con fines históricos, estadísticos o científicos,
  "siempre y cuando dichos datos se encuentren debidamente disociados o a lo menos anonimizados". -/
  | entreAdministraciones (disociadosOAnonimizados : Bool)
  /-- Art. 36, numeral 5: salud, "para solucionar una urgencia que implique intereses vitales de su titular y
  este se encontrare impedido de otorgar su consentimiento". -/
  | urgenciaDeSalud (titularImpedido : Bool)
  /-- Art. 36, numeral 6: "estudios epidemiológicos de interés público", con "los criterios de legalidad,
  proporcionalidad y necesidad". -/
  | estudioEpidemiologico (cumpleLosCriterios : Bool)
  deriving Repr, DecidableEq

/-- El caso concurre con la condición de su numeral. -/
def casoArt36Concurre : SinConsentimientoArt36 → Bool
  | .fuentesPublicas | .autoridadCompetente => true
  | .relacionJuridica b | .entreAdministraciones b | .urgenciaDeSalud b | .estudioEpidemiologico b => b

/-- Lo que se sabe de una entrega de datos a un tercero. -/
structure Entrega where
  /-- Art. 33: "fines directamente relacionados con las funciones legítimas del responsable y del
  destinatario". -/
  finesRelacionados : Bool
  /-- Art. 33: "una de las causales de legitimidad establecidas en esta Ley". -/
  bases : Bases
  /-- Art. 33: "se cuente, además, con el consentimiento del titular". -/
  consentimiento : Bool
  /-- Art. 33: el titular conoce "la finalidad a que se destinarán sus datos y el tipo de actividad del
  tercero". Sin eso el consentimiento no es informado. -/
  informadoDelTercero : Bool
  casosArt36 : List SinConsentimientoArt36 := []
  deriving Repr, DecidableEq

/-- El consentimiento está dado e informado, o no hace falta. Art. 36: "No es necesario contar con el
consentimiento del titular para la transferencia o comunicación de datos personales, en los siguientes
supuestos". -/
def consentimientoResuelto (e : Entrega) : Bool :=
  (e.consentimiento && e.informadoDelTercero) || e.casosArt36.any casoArt36Concurre

/-- Art. 33: las tres condiciones juntas. -/
def transferenciaPermitida (e : Entrega) : Bool :=
  e.finesRelacionados && tratamientoLegitimo e.bases && consentimientoResuelto e

/-- El Art. 36 exime del consentimiento, no de tener una base ni de la relación con las funciones de las
partes. -/
theorem art36_no_exime_de_lo_demas (e : Entrega) (h : transferenciaPermitida e = true) :
    e.finesRelacionados = true ∧ tratamientoLegitimo e.bases = true := by
  simp only [transferenciaPermitida, Bool.and_eq_true] at h
  exact h.1

/-- Tener contrato con el titular es base para tratar sus datos, pero no para entregarlos a un tercero sin
su consentimiento. -/
example : transferenciaPermitida ⟨true, { contrato := true }, false, false, []⟩ = false ∧
    transferenciaPermitida ⟨true, { contrato := true }, true, true, []⟩ = true := by decide

/-- El consentimiento genérico, sin decir a qué tipo de tercero van los datos, no sirve. -/
theorem consentimiento_generico_no_basta (f : Bool) (b : Bases) :
    transferenciaPermitida ⟨f, b, true, false, []⟩ = false := by
  simp [transferenciaPermitida, consentimientoResuelto]

/-! ## Arts. 34 y 35: acceso para prestar un servicio -/

/-- El contrato con el encargado o el tercero que presta el servicio. -/
structure ContratoDeEncargo where
  /-- Art. 34: "tratará únicamente los mismos conforme las instrucciones del responsable". -/
  soloConInstrucciones : Bool
  /-- Art. 34: "no los utilizará para finalidades diferentes a las señaladas en el contrato". -/
  sinOtrasFinalidades : Bool
  /-- Art. 34: "ni que los transferirá o comunicará ni siquiera para su conservación a otras personas". -/
  sinCederlos : Bool
  deriving Repr, DecidableEq

/-- Un acceso legítimo para prestar un servicio. Art. 34: "No se considerará transferencia o comunicación en
el caso de que el encargado acceda a datos personales para la prestación de un servicio al responsable".
Art. 35: lo mismo cuando el acceso de un tercero "sea necesario para la prestación de un servicio al
responsable". -/
def esTransferencia (accesoParaPrestarServicio : Bool) : Bool := !accesoParaPrestarServicio

/-- Arts. 34 y 35: el tratamiento "deberá estar regulado por un contrato" con las tres cláusulas. -/
def contratoDeEncargoCompleto (c : ContratoDeEncargo) : Bool :=
  c.soloConInstrucciones && c.sinOtrasFinalidades && c.sinCederlos

/-- Qué hace el encargado con los datos al terminar. -/
inductive FinDelEncargo where
  | destruye
  | devuelve
  | conserva
  deriving Repr, DecidableEq

/-- Arts. 34 y 35: cumplida la prestación, "los datos personales deberán ser destruidos o devueltos al
responsable del tratamiento de datos personales". -/
def cierreCorrecto : FinDelEncargo → Bool
  | .destruye | .devuelve => true
  | .conserva => false

/-! ## Arts. 56 a 61: transferencia internacional -/

/-- Garantías del Art. 57. -/
structure Garantias where
  /-- Art. 57, literal a: "un estándar igual o mayor a la normativa ecuatoriana vigente". -/
  estandarIgualOMayor : Bool := false
  /-- Art. 57, literal b: "disponibilidad permanente de acciones administrativas o judiciales". -/
  tutelaEfectiva : Bool := false
  /-- Art. 57, literal c: "El derecho a solicitar la reparación integral, de ser el caso." -/
  reparacionIntegral : Bool := false
  /-- Art. 57: el instrumento jurídico que las contiene "deberá ser vinculante". -/
  instrumentoVinculante : Bool := false
  deriving Repr, DecidableEq

/-- Art. 57: valen las tres garantías juntas y en un instrumento vinculante. -/
def garantiasAdecuadas (g : Garantias) : Bool :=
  g.estandarIgualOMayor && g.tutelaEfectiva && g.reparacionIntegral && g.instrumentoVinculante

/-- Art. 58: las normas corporativas vinculantes "deberán cumplir las siguientes condiciones", que son once.
Se da la lista de los numerales cumplidos. -/
def normasCorporativasCompletas (numeralesCumplidos : List Nat) : Bool :=
  (List.range 11).all fun i => numeralesCumplidos.contains (i + 1)

/-- Los once casos del Art. 60. -/
inductive CasoExcepcional where
  /-- Art. 60, numeral 1: "cumplimiento de competencias institucionales". -/
  | competenciasInstitucionales
  /-- Art. 60, numeral 2: "consentimiento explícito a la transferencia o comunicación propuesta, tras haber
  sido informado de los posibles riesgos". -/
  | consentimientoExplicito (informadoDeLosRiesgos : Bool)
  /-- Art. 60, numeral 3: "una obligación legal o regulatoria". -/
  | obligacionLegal
  /-- Art. 60, numeral 4: "la ejecución de un contrato entre el titular y el responsable". -/
  | contratoConElTitular
  /-- Art. 60, numeral 5: "razones de interés público". -/
  | interesPublico
  /-- Art. 60, numeral 6: "colaboración judicial internacional". -/
  | colaboracionJudicial
  /-- Art. 60, numeral 7: "investigación de infracciones". -/
  | investigacionDeInfracciones
  /-- Art. 60, numeral 8: "cooperación internacional entre Estados". -/
  | cooperacionEntreEstados
  /-- Art. 60, numeral 9: "operaciones bancarias y bursátiles". -/
  | operacionesBancarias
  /-- Art. 60, numeral 10: "la formulación, el ejercicio o la defensa de reclamaciones, acciones
  administrativas o jurisdiccionales y recursos". -/
  | reclamaciones
  /-- Art. 60, numeral 11: intereses vitales, "cuando el interesado esté física o jurídicamente
  incapacitado para dar su consentimiento". -/
  | interesesVitales (interesadoIncapacitado : Bool)
  deriving Repr, DecidableEq

/-- El caso concurre con la condición de su numeral. -/
def casoArt60Concurre : CasoExcepcional → Bool
  | .consentimientoExplicito b | .interesesVitales b => b
  | _ => true

/-- Lo que se sabe de un envío de datos a otro país. -/
structure Envio where
  /-- Art. 56: la Autoridad declaró el nivel adecuado con "resolución motivada". -/
  destinoDeclaradoAdecuado : Bool := false
  /-- Art. 61: hay "resolución de no adecuación". -/
  resolucionDeNoAdecuacion : Bool := false
  garantias : Garantias := {}
  /-- Numerales del Art. 58 que cumplen las normas corporativas presentadas. -/
  numeralesArt58 : List Nat := []
  casosArt60 : List CasoExcepcional := []
  /-- Art. 59: "se requerirá la autorización de la Autoridad de Protección de Datos". -/
  autorizacion : Bool := false
  /-- Art. 59: "deberá ser registradas previamente en el Registro Nacional de Protección de Datos
  Personales". -/
  registradoAntes : Bool := false
  deriving Repr, DecidableEq

/-- Art. 56: "se podrán transferir o comunicar datos personales a países, organizaciones y personas
jurídicas en general que brinden niveles adecuados de protección". Art. 61: vale mientras no haya
resolución de no adecuación. -/
def nivelAdecuadoVigente (e : Envio) : Bool :=
  e.destinoDeclaradoAdecuado && !e.resolucionDeNoAdecuacion

/-- Los mecanismos que no dependen del nivel del país. -/
def otroMecanismo (e : Envio) : Bool :=
  garantiasAdecuadas e.garantias || normasCorporativasCompletas e.numeralesArt58 ||
    e.casosArt60.any casoArt60Concurre || e.autorizacion

/-- El envío es posible: tiene un mecanismo y está registrado antes. El registro se exige con cualquier
mecanismo (I-1820). -/
def envioPermitido (e : Envio) : Bool :=
  (nivelAdecuadoVigente e || otroMecanismo e) && e.registradoAntes

/-- Art. 61: después de la resolución de no adecuación "no procederán transferencias de datos personales,
salvo que operen otros mecanismos de transferencia". Queda exactamente lo que permitan los otros. -/
theorem no_adecuacion_deja_los_otros (e : Envio) :
    envioPermitido { e with resolucionDeNoAdecuacion := true } =
      (otroMecanismo e && e.registradoAntes) := by
  simp [envioPermitido, nivelAdecuadoVigente, otroMecanismo]

/-- Un país declarado adecuado no necesita garantías adicionales; uno sin declarar, sí. -/
example : envioPermitido { destinoDeclaradoAdecuado := true, registradoAntes := true } = true ∧
    envioPermitido { registradoAntes := true } = false ∧
    envioPermitido { garantias := ⟨true, true, true, true⟩, registradoAntes := true } = true := by decide

/-- Las tres garantías en un documento que no obliga no sirven. -/
theorem garantias_sin_vinculo_no_bastan (a b c : Bool) :
    garantiasAdecuadas ⟨a, b, c, false⟩ = false := by
  simp [garantiasAdecuadas]

/-- A las normas corporativas les bastan los once numerales y no diez. -/
example : normasCorporativasCompletas [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = true ∧
    normasCorporativasCompletas [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = false := by decide

end LeyesEcuador.LOPDP
