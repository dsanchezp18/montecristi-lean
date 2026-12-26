import LeyesEcuador.Ninez.ConaAdoptabilidad

/-!
# Fases de la adopción (Código de la Niñez y Adolescencia, Arts. 166 a 189 y 284 a 287)

Autor: Daniel Sánchez

La fase administrativa (Arts. 166 a 174), la inscripción (Art. 176), la nulidad (Arts. 177 y 178),
el seguimiento (Art. 179), la adopción internacional (Arts. 180 a 186) y el juicio (Arts. 284 a
286). Las cifras son las de la Ley para la Agilización de la Adopción, de 14 de agosto de 2026.
-/

namespace LeyesEcuador.Ninez

open COGEP (Calendario enTermino enPlazo semanaHabil)

/-! ## Art. 166: preasignación -/

/-- Art. 166: se prohíbe "La preasignación de una familia a un niño, niña o adolescente, excepto en
casos de difícil adopción, ya sea por enfermedad, discapacidad, edad mayor a 4 años u otros
debidamente justificados". "Mayor a 4 años" se lee como quien ya cumplió cuatro (I-1901). -/
def preasignacionPermitida (edad : Nat) (enfermedad discapacidad otroMotivoJustificado : Bool) : Bool :=
  decide (4 ≤ edad) || enfermedad || discapacidad || otroMotivoJustificado

/-- Art. 166, numeral 2: no hay emparentamiento "antes de la declaratoria legal de adoptabilidad, de
la elaboración, presentación y aprobación del informe sobre su situación física, psicológica, legal,
familiar y social y de la declaratoria de idoneidad del adoptante." Art. 174: el niño y la futura
familia deben haber recibido "una preparación adecuada". -/
def emparentamientoPermitido (adoptable informeAprobado adoptanteIdoneo preparados : Bool) : Bool :=
  adoptable && informeAprobado && adoptanteIdoneo && preparados

/-! ## Art. 168: reserva de los informes -/

/-- Quién pide ver los informes y estudios de una adopción. -/
inductive SolicitanteDeInformes where
  | adoptado (edad : Nat)
  | padreAdoptivo
  /-- Otra persona legitimada para la acción de nulidad (Art. 178). -/
  | legitimadoParaLaNulidad
  | otro
  deriving Repr, DecidableEq

/-- Art. 168: "Estos informes y estudios son reservados". Y: "Podrán acceder a ellos el adoptado que
haya cumplido dieciocho años, sus padres adoptivos y las personas legitimadas para la acción de
nulidad de la adopción." El adoptado también puede demandar la nulidad (Art. 178), pero aquí sigue
la regla de edad que el artículo pone para él (I-1927). -/
def puedeVerInformesDeAdopcion : SolicitanteDeInformes → Bool
  | .adoptado edad => decide (18 ≤ edad)
  | .padreAdoptivo | .legitimadoParaLaNulidad => true
  | .otro => false

example : puedeVerInformesDeAdopcion (.adoptado 18) = true ∧
    puedeVerInformesDeAdopcion (.adoptado 17) = false ∧
    puedeVerInformesDeAdopcion .otro = false := by decide

/-! ## Arts. 168.1 a 168.4: informe e idoneidad -/

/-- Art. 168.1: el informe "no podrá superar el término máximo de cuarenta y cinco días contados
desde que la Unidad Técnica de Adopciones recibió la notificación de la declaratoria de
adoptabilidad." -/
def informeDeSituacionATiempo (cal : Calendario) (notificacion emision : Nat) : Bool :=
  enTermino cal 45 notificacion emision

/-- Art. 168.4: la idoneidad se resuelve en "el término máximo de cuarenta y cinco días contados
desde que la Unidad Técnica de Adopciones procedió al registro de los candidatos a adoptantes." -/
def idoneidadATiempo (cal : Calendario) (registro resolucion : Nat) : Bool :=
  enTermino cal 45 registro resolucion

/-- Sin feriados, cuarenta y cinco días hábiles son nueve semanas: el día 63 llega y el 64 no. -/
example : idoneidadATiempo (semanaHabil []) 0 63 = true ∧ idoneidadATiempo (semanaHabil []) 0 64 = false := by
  decide

/-- Art. 168.3: la idoneidad "Tendrá una vigencia de dos años contados desde su emisión y podrá ser
actualizada y renovada a petición de los candidatos a adoptantes". Termina antes si se revoca o se
suspende. -/
def idoneidadVigente (meses diasSueltos : Nat) (revocadaOSuspendida : Bool) : Bool :=
  !revocadaOSuspendida && !masDeMeses 24 meses diasSueltos

/-- Suspensión temporal de la idoneidad: días de la notificación, plazo que se dio para subsanar y
día en que se pide otra evaluación. -/
structure SuspensionTemporal where
  notificacion : Nat
  diasParaSubsanar : Nat
  nuevaSolicitud : Nat
  deriving Repr

/-- Art. 168.4: el plazo para subsanar "no podrá exceder de diez días contados desde la notificación
de la resolución de suspensión temporal." La nueva evaluación se pide "dentro del plazo máximo de
diez días contados desde el vencimiento del plazo otorgado para subsanar las observaciones." -/
def nuevaEvaluacionATiempo (s : SuspensionTemporal) : Bool :=
  decide (s.diasParaSubsanar ≤ 10) && decide (s.notificacion ≤ s.nuevaSolicitud) &&
    decide (s.nuevaSolicitud ≤ s.notificacion + s.diasParaSubsanar + 10)

/-- Desde la suspensión nunca pasan más de veinte días de calendario. -/
theorem nueva_evaluacion_en_veinte_dias (s : SuspensionTemporal) (h : nuevaEvaluacionATiempo s = true) :
    s.nuevaSolicitud ≤ s.notificacion + 20 := by
  simp only [nuevaEvaluacionATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-! ## Arts. 170 a 174: comité, asignación y emparentamiento -/

/-- Art. 170: tres miembros, "dos por el Ministerio encargado de los asuntos de inclusión económica
y social y uno por el gobierno municipal donde tenga jurisdicción cada comité." -/
def comiteBienIntegrado (delMinisterio delMunicipio : Nat) : Bool :=
  delMinisterio == 2 && delMunicipio == 1

/-- Art. 171: no pueden ser miembros los representantes de agencias de adopción, sus empleados, "y
sus parientes hasta el cuarto grado de consanguinidad o segundo de afinidad." -/
def puedeSerMiembroDelComite (tieneExperiencia trabajaEnUnaAgencia : Bool)
    (consanguinidadConLaAgencia afinidadConLaAgencia : Option Nat) : Bool :=
  tieneExperiencia && !trabajaEnUnaAgencia &&
    (match consanguinidadConLaAgencia with
      | some g => decide (4 < g)
      | none => true) &&
    (match afinidadConLaAgencia with
      | some g => decide (2 < g)
      | none => true)

/-- Art. 173: el comité niega la asignación "Cuando los adolescentes no consientan en la asignación
o los niños y niñas emitan opinión contraria a su adopción" y "Cuando los candidatos a adoptantes
desistan de adoptar al niño, niña o adolescente o no se pronuncien dentro del plazo establecido." -/
def asignacionNegada (consienteONoSeOpone candidatosDesisten candidatosNoSePronunciaron : Bool) : Bool :=
  !consienteONoSeOpone || candidatosDesisten || candidatosNoSePronunciaron

/-- Art. 174: el emparentamiento "durará como máximo el término de cuarenta días, contados desde la
aceptación de la asignación, expresada por la familia y por la niña, niño o adolescente." -/
def emparentamientoDentroDelTermino (cal : Calendario) (aceptacion fin : Nat) : Bool :=
  enTermino cal 40 aceptacion fin

/-! ## Arts. 176 a 179: inscripción, nulidad y seguimiento -/

/-- Art. 176: el Registro Civil inscribe "en el término de tres días desde la notificación de la
sentencia." -/
def inscripcionATiempo (cal : Calendario) (notificacion inscripcion : Nat) : Bool :=
  enTermino cal 3 notificacion inscripcion

/-- Causas de nulidad del Art. 177. -/
structure DefectosDeLaAdopcion where
  documentosFalsos : Bool
  /-- "Inobservancia del requisito de edad del adoptado según el artículo 157". -/
  edadDelAdoptadoInvalida : Bool
  faltaRequisitoDelAdoptante : Bool
  consentimientoOmitidoOViciado : Bool
  /-- "Incumplimiento de la exigencia contemplada en el artículo 160 para la adopción por el tutor."
  -/
  tutorSinCuentasAprobadas : Bool
  deriving Repr

/-- Art. 177: la adopción se anula por "Falsedad de los informes o documentos necesarios para
concederla", "Falta de alguno de los requisitos que debe reunir el adoptante, según el artículo 159"
u "Omisión o vicio de los consentimientos requeridos por el artículo 161", además de los defectos de
los Arts. 157 y 160. Art. 178: "Esta acción prescribe en el plazo de dos años contados desde la
inscripción de la sentencia de adopción en el Registro Civil." -/
def nulidadProcede (d : DefectosDeLaAdopcion) (mesesDesdeLaInscripcion diasSueltos : Nat) : Bool :=
  (d.documentosFalsos || d.edadDelAdoptadoInvalida || d.faltaRequisitoDelAdoptante ||
    d.consentimientoOmitidoOViciado || d.tutorSinCuentasAprobadas) &&
    !masDeMeses 24 mesesDesdeLaInscripcion diasSueltos

/-- Una adopción que no cumple los requisitos de los Arts. 157 y 159 se puede anular en los dos
primeros años. -/
theorem sin_requisitos_se_anula (s : SolicitudDeAdopcion) (m : Nat) (hm : m < 24)
    (h : requisitosDeLosAdoptantes s.adoptantes = false) :
    nulidadProcede ⟨false, !adoptablePorEdad s.edadDelAdoptado s.vinculo,
      !requisitosDeLosAdoptantes s.adoptantes, false, false⟩ m 0 = true := by
  have h1 : ¬ 24 < m := by omega
  simp [nulidadProcede, masDeMeses, h, h1]

/-- Pasados dos años y un día, ni la falsedad de los documentos permite anularla. -/
theorem nulidad_prescribe (d : DefectosDeLaAdopcion) {m ds : Nat}
    (h : masDeMeses 24 m ds = true) : nulidadProcede d m ds = false := by
  simp [nulidadProcede, h]

example : nulidadProcede ⟨true, false, false, false, false⟩ 24 0 = true ∧
    nulidadProcede ⟨true, false, false, false, false⟩ 24 1 = false := by decide

/-- Art. 179: "En el primer año se emitirán tres informes de seguimiento; en el segundo año se
expedirán dos informes de seguimiento; y, en el tercero, cuarto y quinto año, se elaborará un
informe de seguimiento por cada año". `anio` se cuenta desde 1. -/
def informesDeSeguimiento (anio : Nat) : Nat :=
  if anio = 0 then 0 else if anio = 1 then 3 else if anio = 2 then 2 else if anio ≤ 5 then 1 else 0

/-- Son ocho informes en cinco años. -/
theorem ocho_informes : ((List.range 6).map informesDeSeguimiento).sum = 8 := by decide

/-! ## Arts. 180 a 186: adopción internacional -/

/-- Dónde vive quien quiere adoptar. -/
inductive DomicilioDelAdoptante where
  /-- Vive en otro Estado. `convenioConElEstado`: ese Estado y el Ecuador suscribieron un convenio de
  adopción. `convenioConEntidad`: a falta de él, hay convenio con una entidad intermediaria acreditada
  (Art. 182, numeral 2). `mesesDeResidencia` cuenta si no es su país de origen. -/
  | enElExterior (convenioConElEstado convenioConEntidad enPaisDeOrigen : Bool) (mesesDeResidencia : Nat)
  | enEcuador (extranjero : Bool) (mesesDeDomicilio : Nat)
  deriving Repr, DecidableEq

/-- Art. 180: es internacional la adopción en que los candidatos "tienen su domicilio habitual en
otro Estado con el que el Ecuador haya suscrito un convenio de adopción; así como aquella en la que
el o los candidatos a adoptantes son extranjeros, domiciliados en el Ecuador por un tiempo inferior
a tres años." Y: "En caso de no estar domiciliado en su país de origen, el solicitante deberá
acreditar una residencia mínima de tres años en otro país con el que el Ecuador haya suscrito un
convenio de adopción."

Art. 182, numeral 2: "A falta de lo dispuesto en el numeral anterior, la existencia de un convenio
sobre adopción entre el Ecuador y una entidad que intermedie la adopción internacional". Ese convenio
suple al que falta con el Estado (I-1928). -/
def esAdopcionInternacional : DomicilioDelAdoptante → Bool
  | .enElExterior conElEstado conEntidad enPaisDeOrigen meses =>
    (conElEstado || conEntidad) && (enPaisDeOrigen || decide (36 ≤ meses))
  | .enEcuador extranjero meses => extranjero && decide (meses < 36)

/-- Un ecuatoriano que vive en Ecuador adopta siempre por la vía nacional; un extranjero, desde los
tres años de domicilio. -/
example : esAdopcionInternacional (.enEcuador false 1) = false ∧
    esAdopcionInternacional (.enEcuador true 35) = true ∧
    esAdopcionInternacional (.enEcuador true 36) = false := by decide

/-- Quien vive en su país de origen no necesita acreditar tiempo; en un tercer país, tres años. -/
example : esAdopcionInternacional (.enElExterior true false true 0) = true ∧
    esAdopcionInternacional (.enElExterior true false false 12) = false ∧
    esAdopcionInternacional (.enElExterior true false false 36) = true := by decide

/-- Art. 159, numeral 1: "Estar domiciliados en el Ecuador o en uno de los estados con los cuales el
Ecuador haya suscrito convenios de adopción". Quien vive en el exterior solo adopta por la vía
internacional, con sus condiciones de convenio y residencia. -/
def domicilioAceptable : DomicilioDelAdoptante → Bool
  | .enEcuador _ _ => true
  | d => esAdopcionInternacional d

/-- Sin convenio con el Estado de residencia ni con una entidad intermediaria, quien vive en el
exterior no puede adoptar por ninguna de las dos vías. -/
theorem sin_convenio_no_adopta (enPaisDeOrigen : Bool) (meses : Nat) :
    domicilioAceptable (.enElExterior false false enPaisDeOrigen meses) = false ∧
      esAdopcionInternacional (.enElExterior false false enPaisDeOrigen meses) = false :=
  ⟨rfl, rfl⟩

/-- El convenio con una entidad abre la vía aunque falte el convenio con el Estado. -/
example : domicilioAceptable (.enElExterior false true true 0) = true := by decide

/-- Art. 184: la Unidad Técnica informa "en un plazo no mayor de treinta días". Si hay errores, los
peticionarios completan o rectifican "en un plazo no mayor de sesenta días". Tope en días de
calendario. -/
def plazoDelTramiteInternacional (hayErrores : Bool) : Nat := if hayErrores then 30 + 60 else 30

/-- Art. 185: el juez autoriza la salida solo si viaja "en compañía de por lo menos uno de los
adoptantes" y si la autoridad central confiere el certificado del Convenio de La Haya, con la
sentencia ejecutoriada. -/
def salidaDelAdoptadoAutorizada (sentenciaEjecutoriada viajaConUnAdoptante certificadoDeLaHaya : Bool) : Bool :=
  sentenciaEjecutoriada && viajaConUnAdoptante && certificadoDeLaHaya

/-- Art. 186: el seguimiento cesa "luego de transcurridos dos años desde la fecha de la adopción" y
"será cuatrimestral durante el primer año y semestral en el segundo." Informes por año. -/
def informesInternacionales (anio : Nat) : Nat :=
  if anio = 1 then 12 / 4 else if anio = 2 then 12 / 6 else 0

/-- En los dos primeros años la adopción internacional tiene tantos informes como la nacional;
después, ninguno. -/
theorem seguimiento_igual_dos_anios :
    informesInternacionales 1 = informesDeSeguimiento 1 ∧ informesInternacionales 2 = informesDeSeguimiento 2 ∧
      informesInternacionales 3 < informesDeSeguimiento 3 := by decide

/-! ## Arts. 284 a 286: juicio -/

/-- Art. 284: "Dentro de las setenta y dos horas de presentada la demanda, el Juez examinará si la
misma cumple con los requisitos de ley". Si faltan documentos, "el Juez concederá tres días para
completar la demanda." -/
def examenDeLaDemandaATiempo (horas : Nat) : Bool := decide (horas ≤ 72)

/-- Art. 285: la audiencia se realiza "dentro de los siguientes cinco días hábiles contados desde la
notificación de la providencia que la convoca". -/
def audienciaDeAdopcionATiempo (cal : Calendario) (notificacion audiencia : Nat) : Bool :=
  enTermino cal 5 notificacion audiencia

/-- Art. 286: si hay dudas sobre la paternidad o maternidad, se ordena un examen de ADN; "Si estos
últimos se niegan injustificadamente a la práctica del examen, se tendrá por negado el
consentimiento." -/
def consentimientoTrasElADN (consintio seOrdenoADN seNiegaSinJustificacion : Bool) : Bool :=
  consintio && !(seOrdenoADN && seNiegaSinJustificacion)

/-- Los términos en días hábiles de una adopción por consentimiento de los progenitores, en orden:
calificar (Art. 158.5), reconocer firma, audiencia, informe de situación (Art. 168.1),
emparentamiento (Art. 174), audiencia del juicio (Art. 285) e inscripción (Art. 176). -/
def terminosDeLaAdopcionPorConsentimiento : List Nat := [3, 3, 15, 45, 40, 5, 3]

/-- Suman 114 días hábiles. No es la duración del trámite: faltan la investigación (hasta tres
meses), la asignación y la sentencia, que tienen plazo aparte o no lo tienen. -/
theorem terminos_suman_114 : terminosDeLaAdopcionPorConsentimiento.sum = 114 := by decide

end LeyesEcuador.Ninez
