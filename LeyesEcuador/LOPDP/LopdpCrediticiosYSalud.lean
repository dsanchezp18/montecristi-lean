import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.LOPDP.LopdpPlazos

/-!
# Datos crediticios y datos de salud (LOPDP, Arts. 28 a 32)

Autor: Daniel Sánchez

El Art. 28 permite informar sobre la solvencia de una persona con datos de fuentes públicas o del
acreedor, solo para analizar su crédito y solo hasta cinco años desde que la deuda fue exigible. El Art. 29
da al titular acceso gratuito a su historial y quince días de plazo para que la fuente resuelva su reclamo.

Los Arts. 30 y 31 dicen cuándo se tratan datos de salud sin consentimiento, y los Arts. 31 y 32, cuándo hace
falta autorización de la Autoridad.

Lean prueba que una deuda que ya no se puede comunicar tampoco se podrá comunicar después, y que la
investigación con datos de salud identificables siempre necesita autorización.

Las lecturas que el texto no fija son I-1817, I-1818 e I-1819 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

open CodigoCivil (Fecha finPlazoAnios)

/-! ## Art. 28: datos crediticios -/

/-- De dónde sale el dato crediticio. -/
inductive FuenteCrediticia where
  /-- Art. 28: "fuentes de acceso público". -/
  | accesoPublico
  /-- Art. 28: "informaciones facilitadas por el acreedor". -/
  | acreedor
  | otra
  deriving Repr, DecidableEq

/-- Art. 28: "Salvo prueba en contrario será legítimo y lícito el tratamiento de datos destinados a informar
sobre la solvencia patrimonial o crediticia", si vienen de fuentes públicas o del acreedor. -/
def presuncionDeLicitud (f : FuenteCrediticia) (pruebaEnContrario : Bool) : Bool :=
  decide (f ≠ .otra) && !pruebaEnContrario

/-- Último día en que se puede comunicar una deuda exigible desde `exigible`. Art. 28: "en ningún caso
podrán comunicarse los datos crediticios" de obligaciones económicas, financieras, bancarias o comerciales
"una vez transcurridos cinco años desde que la obligación a la que se refieran se haya hecho exigible". Los
cinco años corren hasta la medianoche de su último día (Código Civil, Art. 33). -/
def ultimoDiaParaComunicar (exigible : Fecha) : Fecha := finPlazoAnios exigible 5

/-- El dato se puede comunicar ese día: para analizar el crédito, y dentro de los cinco años. Art. 28: "Tales
datos pueden ser utilizados solamente para esa finalidad de análisis" (I-1817). -/
def puedeComunicarseDeuda (paraAnalizarElCredito : Bool) (exigible comunicacion : Fecha) : Bool :=
  paraAnalizarElCredito && decide (comunicacion.ordinal ≤ (ultimoDiaParaComunicar exigible).ordinal)

/-- Pasados los cinco años la prohibición es definitiva: ninguna fecha posterior la levanta. -/
theorem deuda_vieja_no_se_comunica_despues (p : Bool) (e f g : Fecha) (hfg : f.ordinal ≤ g.ordinal)
    (h : puedeComunicarseDeuda true e f = false) : puedeComunicarseDeuda p e g = false := by
  simp only [puedeComunicarseDeuda, Bool.true_and, decide_eq_false_iff_not] at h
  have : ¬ g.ordinal ≤ (ultimoDiaParaComunicar e).ordinal := by omega
  simp [puedeComunicarseDeuda, this]

/-- Una deuda exigible desde el 10 de marzo de 2021 se puede informar hasta el 10 de marzo de 2026. -/
example : puedeComunicarseDeuda true ⟨2021, 3, 10⟩ ⟨2026, 3, 10⟩ = true ∧
    puedeComunicarseDeuda true ⟨2021, 3, 10⟩ ⟨2026, 3, 11⟩ = false := by decide

/-- Una finalidad distinta no se permite ni con una deuda reciente. -/
theorem sin_otra_finalidad (e c : Fecha) : puedeComunicarseDeuda false e c = false := rfl

/-! ## Art. 29: derechos frente a los burós y las fuentes -/

/-- Art. 29, numeral 2: el acceso del titular "será gratuito, cuantas veces lo requiera". Costo de la
consulta número `n`, en centavos. -/
def costoDeConsultarMiHistorial (_n : Nat) : Centavos := 0

/-- Art. 29, numeral 3: "Las fuentes de información, dentro del plazo de quince días de presentada la
solicitud, deberán resolverla admitiéndola o rechazándola motivadamente." -/
def plazoDeLaFuente : Nat := 15

/-- La fuente resolvió a tiempo la solicitud. -/
def fuenteResuelveATiempo (solicitud resolucion : Nat) : Bool :=
  COGEP.enPlazo plazoDeLaFuente solicitud resolucion

/-- Es el mismo plazo de los Arts. 13 a 16: reclamar a la fuente no es más lento que reclamar a cualquier
otro responsable. -/
theorem fuente_mismo_plazo (d : Derecho) (s r : Nat) :
    fuenteResuelveATiempo s r = atendidoATiempo d s r := by cases d <;> rfl

/-- Art. 29, numeral 3: el titular puede pedir que los reportes digan "que la información materia de la
solicitud está siendo revisada a pedido del titular", "en tanto se sigue el proceso de revisión". -/
def reporteDebeAdvertir (loPidioElTitular revisionEnCurso : Bool) : Bool :=
  loPidioElTitular && revisionEnCurso

/-! ## Arts. 30 y 31: salud sin consentimiento -/

/-- Lo que se alega para tratar datos de salud sin consentimiento. -/
structure MotivoDeSalud where
  /-- Art. 30: "interés público esencial en el ámbito de la salud". -/
  interesPublicoEsencial : Bool := false
  /-- Art. 30: "proporcional al objetivo perseguido, respetar en lo esencial el derecho a la protección de
  datos". -/
  proporcionalYRespetuoso : Bool := false
  /-- Art. 30: "interés público en el ámbito de la salud pública, como en el caso de amenazas
  transfronterizas graves para la salud". -/
  saludPublica : Bool := false
  /-- Art. 30: "medidas adecuadas y específicas". Las piden los dos casos de interés público. -/
  medidasAdecuadas : Bool := false
  /-- Art. 31, numeral 1: "proteger intereses vitales del interesado". -/
  interesVital : Bool := false
  /-- Art. 31, numeral 1: "el interesado no esté capacitado, física o jurídicamente, para dar su
  consentimiento". -/
  noPuedeConsentir : Bool := false
  /-- Art. 31, numeral 1: "medicina preventiva o laboral, evaluación de la capacidad laboral del trabajador,
  diagnóstico médico, prestación de asistencia o tratamiento de tipo sanitario o social, o gestión de los
  sistemas y servicios de asistencia sanitaria". -/
  finMedico : Bool := false
  /-- Art. 31, numeral 1: "sobre la base de la legislación especializada sobre la materia o en virtud de un
  contrato con un profesional sanitario". -/
  conLeyOContrato : Bool := false
  /-- Art. 31, numeral 1: "un profesional sujeto a la obligación de secreto profesional, o bajo su
  responsabilidad". -/
  profesionalConSecreto : Bool := false
  deriving Repr, DecidableEq

/-- Se pueden tratar datos de salud sin consentimiento. Art. 30: "No se requerirá el consentimiento del
titular" en los dos casos de interés público; Art. 31, numeral 1: "El titular de la información deberá
brindar su consentimiento previo conforme lo determina esta Ley, salvo en los casos" que siguen. El secreto
profesional se exige en todos los fines médicos (I-1818). -/
def saludSinConsentimiento (m : MotivoDeSalud) : Bool :=
  (m.interesPublicoEsencial && m.proporcionalYRespetuoso && m.medidasAdecuadas) ||
    (m.saludPublica && m.medidasAdecuadas) || (m.interesVital && m.noPuedeConsentir) ||
    (m.finMedico && m.conLeyOContrato && m.profesionalConSecreto)

/-- Una emergencia no basta si la persona puede consentir. -/
example : saludSinConsentimiento { interesVital := true } = false ∧
    saludSinConsentimiento { interesVital := true, noPuedeConsentir := true } = true := by decide

/-- Sin medidas de protección, ningún interés público exime del consentimiento. -/
theorem interes_publico_pide_medidas (a b c : Bool) :
    saludSinConsentimiento { interesPublicoEsencial := a, saludPublica := b,
                             proporcionalYRespetuoso := c } = false := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Arts. 31 y 32: autorización de la Autoridad -/

/-- Uso de datos de salud que se quiere hacer. -/
structure UsoDeSalud where
  anonimizados : Bool
  /-- Art. 32: datos "que consten en las instituciones que conforman el Sistema Nacional de Salud", tratados
  "con fines de investigación científica". -/
  investigacionConDatosDelSistema : Bool
  deriving Repr, DecidableEq

/-- Hace falta autorización previa de la Autoridad. Art. 31, numeral 3: "Todo tratamiento de datos de salud
anonimizados deberá ser autorizado previamente por la Autoridad de Protección de Datos Personales." Art. 32:
la investigación se permite "siempre que según el caso encuentren anonimizados, o dicho tratamiento sea
autorizado". Para la investigación rige el Art. 32, que es la regla especial (I-1819). -/
def necesitaAutorizacion (u : UsoDeSalud) : Bool :=
  if u.investigacionConDatosDelSistema then !u.anonimizados else u.anonimizados

/-- Investigar con datos de salud que identifican al paciente siempre necesita autorización. -/
theorem investigar_con_identidad_pide_autorizacion :
    necesitaAutorizacion ⟨false, true⟩ = true := rfl

/-- Lo que se presenta para obtener la autorización. -/
structure SolicitudDeSalud where
  /-- Art. 31, numeral 3: "un protocolo técnico que contenga los parámetros necesarios". -/
  protocoloTecnico : Bool
  /-- Art. 32: "previo informe de la Autoridad Sanitaria Nacional". -/
  informeSanitario : Bool
  /-- Art. 31, numeral 3: "el informe previo favorable emitido por la Autoridad Sanitaria". -/
  informeFavorable : Bool
  deriving Repr, DecidableEq

/-- La solicitud está completa. El Art. 31 pide protocolo e informe favorable; el Art. 32 solo pide que haya
informe. -/
def solicitudCompleta (u : UsoDeSalud) (s : SolicitudDeSalud) : Bool :=
  if u.investigacionConDatosDelSistema then s.informeSanitario
  else s.protocoloTecnico && s.informeSanitario && s.informeFavorable

/-- Un informe desfavorable impide el trámite del Art. 31, pero no el del Art. 32. -/
example : solicitudCompleta ⟨true, false⟩ ⟨true, true, false⟩ = false ∧
    solicitudCompleta ⟨false, true⟩ ⟨true, true, false⟩ = true := by decide

end LeyesEcuador.LOPDP
