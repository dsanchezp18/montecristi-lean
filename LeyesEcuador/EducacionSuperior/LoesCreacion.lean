import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Educacion

/-!
# Creación de instituciones y títulos (Ley Orgánica de Educación Superior, Arts. 108, 108.1, 109, 110, 112, 113, 115.1, 117, 118, 121, 122, 126 a 128, 133, 134 y 159)

Autor: Daniel Sánchez

Los informes que hacen falta para crear una universidad, un instituto o un
conservatorio; los tres plazos de cien días; los requisitos del proyecto que se
pueden contar; el término para transferir los bienes, y qué títulos puede dar
cada tipo de institución.

Los tres plazos de cien días van uno detrás de otro (I-2421). El 50 % de la
planta docente debe reunir las dos condiciones a la vez, tiempo completo y
posgrado (I-2422). Los noventa días del Art. 113 son un término y corren en días
hábiles (I-2423). Los conservatorios universitarios dan posgrados en artes
(I-2424).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Arts. 108, 108.1 y 115.1: informes -/

/-- Los tres informes, cada uno favorable o no. Un informe que no se pidió
cuenta como no favorable: "No se dará el trámite de Ley para la creación si se
hubiere prescindido de alguno de estos informes o si fuesen desfavorables"
(Art. 108). -/
structure InformesFavorables where
  consejoDeEducacionSuperior : Bool
  aseguramientoDeLaCalidad : Bool
  planificacionNacional : Bool
  deriving DecidableEq, Repr

/-- Art. 108: las universidades y escuelas politécnicas "se crearán por Ley,
previo informe favorable vinculante del Consejo de Educación Superior a la
Asamblea Nacional", con los informes previos de planificación y de calidad.
Arts. 108.1 y 115.1: conservatorios e institutos se crean "mediante resolución
expedida por el Consejo de Educación Superior, previo informes favorables del
Consejo de Aseguramiento de la Calidad de la Educación Superior, y del organismo
nacional de planificación". Es la regla del Art. 354 de la Constitución. -/
def puedeCrearse (tipo : Constitucion.TipoIES) (acto : Constitucion.ActoDeCreacion)
    (i : InformesFavorables) : Bool :=
  Constitucion.creacionValida tipo acto i.consejoDeEducacionSuperior i.aseguramientoDeLaCalidad
    i.planificacionNacional

/-- Sin informe favorable de calidad o de planificación no se crea ninguna
institución, de ningún tipo y por ningún acto. -/
theorem informes_indispensables (t : Constitucion.TipoIES) (a : Constitucion.ActoDeCreacion)
    (i : InformesFavorables) (h : puedeCrearse t a i = true) :
    i.aseguramientoDeLaCalidad = true ∧ i.planificacionNacional = true := by
  cases t <;> cases a <;> simp_all [puedeCrearse, Constitucion.creacionValida]

/-! ## Arts. 108 y 112: plazos -/

/-- Art. 108: planificación presenta su informe "en un plazo máximo de 100
días"; luego el organismo de calidad "tendrá un plazo máximo de 100 días para
presentarlo". Art. 112: el Consejo de Educación Superior "tendrá un plazo máximo
de 100 días para realizar un análisis técnico de los requisitos". -/
def plazoDeCadaInforme : Nat := 100

/-- Días que tomó cada informe: planificación, calidad y análisis final. -/
def informesATiempo (planificacion calidad analisis : Nat) : Bool :=
  decide (planificacion ≤ plazoDeCadaInforme ∧ calidad ≤ plazoDeCadaInforme ∧
    analisis ≤ plazoDeCadaInforme)

/-- Los plazos son sucesivos (I-2421): si todos cumplen, los informes toman a lo
sumo trescientos días. -/
theorem trescientos_dias (p c a : Nat) (h : informesATiempo p c a = true) : p + c + a ≤ 300 := by
  have := of_decide_eq_true h
  simp only [plazoDeCadaInforme] at this
  omega

/-- Art. 112: "No se admitirá acción de silencio administrativo." Pasado el
plazo sin informe, el proyecto no queda aprobado, por muchos días que pasen. -/
def aprobadoPorSilencio (_diasDeRetraso : Nat) : Bool := false

/-! ## Arts. 109, 110 y 113: proyecto y bienes -/

/-- Lo que se puede contar de un proyecto de universidad. Los demás requisitos
del Art. 109 son juicios técnicos y van en un solo campo. -/
structure ProyectoDeUniversidad where
  publica : Bool
  docentes : Nat
  /-- Docentes con dedicación a tiempo completo y grado de posgrado. -/
  docentesTiempoCompletoConPosgrado : Nat
  aniosDelEstudioFinanciero : Nat
  acreditaPropiedadDeBienes : Bool
  certificacionDeFinanzas : Bool
  pideRentasDelEstado : Bool
  demasRequisitosCumplidos : Bool
  deriving DecidableEq, Repr

/-- Art. 109: numeral 5, planta docente "con al menos un 50% o más con dedicación
a tiempo completo y con grado académico de posgrado" (I-2422); numeral 7, estudio
económico financiero "proyectado a cinco años"; numeral 9, "Para la creación de
universidades o escuelas politécnicas públicas se deberá contar con la
certificación del Ministerio de Economía y Finanzas". Art. 110: "Se prohíbe la
aprobación de proyectos de creación de universidades o escuelas politécnicas
particulares que para su funcionamiento precisen de asignaciones y rentas del
Estado". -/
def proyectoAprobable (p : ProyectoDeUniversidad) : Bool :=
  decide (0 < p.docentes) &&
    Constitucion.alMenos 50 100 p.docentesTiempoCompletoConPosgrado p.docentes &&
    decide (5 ≤ p.aniosDelEstudioFinanciero) && p.acreditaPropiedadDeBienes &&
    (!p.publica || p.certificacionDeFinanzas) && (p.publica || !p.pideRentasDelEstado) &&
    p.demasRequisitosCumplidos

/-- Un proyecto particular que necesita rentas del Estado no se aprueba, cumpla
lo que cumpla. -/
theorem particular_con_rentas_no_se_aprueba (p : ProyectoDeUniversidad)
    (h1 : p.publica = false) (h2 : p.pideRentasDelEstado = true) :
    proyectoAprobable p = false := by simp [proyectoAprobable, h1, h2]

example : proyectoAprobable ⟨false, 41, 21, 5, true, false, false, true⟩ = true ∧
    proyectoAprobable ⟨false, 41, 20, 5, true, false, false, true⟩ = false ∧
    proyectoAprobable ⟨true, 40, 20, 5, true, false, true, true⟩ = false := by decide

/-- Art. 113: los patrocinadores "tendrán un término de noventa días para
transferir a ésta el dominio de todos los bienes y recursos que sirvieron de
sustento para la solicitud de creación". Días hábiles (I-2423). -/
def transferenciaATiempo (cal : COGEP.Calendario) (creacion transferencia : Nat) : Bool :=
  COGEP.enTermino cal 90 creacion transferencia

/-- Quien transfiere dentro de noventa días de calendario cumple, sean cuales
sean los feriados. -/
theorem noventa_corridos_bastan (cal : COGEP.Calendario) (c t : Nat) (h1 : c < t)
    (h2 : t - c ≤ 90) : transferenciaATiempo cal c t = true := by
  apply COGEP.plazo_dentro_de_termino
  simp [COGEP.enPlazo, Nat.le_of_lt h1, h2]

/-- Art. 113: si no transfieren, el Consejo pide a la Asamblea "la derogatoria de
la Ley de creación de la universidad o escuela politécnica respectiva, la que
quedará automáticamente suspendida, hasta que entre en vigencia la derogatoria
de Ley". -/
inductive EstadoTrasLaCreacion where
  | funciona
  | suspendida
  | extinguida
  deriving DecidableEq, Repr

/-- Art. 113: estado de la universidad vencido el "término de noventa días". -/
def estadoTrasElTermino (transfirio leyDerogada : Bool) : EstadoTrasLaCreacion :=
  if leyDerogada then .extinguida else if transfirio then .funciona else .suspendida

/-! ## Arts. 117, 118, 121 y 122: títulos -/

inductive TipoDeInstitucion where
  | universidadOPolitecnica
  | institutoTecnicoOTecnologico
  | institutoUniversitario
  | conservatorio
  | conservatorioUniversitario
  deriving DecidableEq, Repr

inductive Titulo where
  /-- Técnico superior o tecnólogo superior. -/
  | tecnologicoSuperior
  | tecnologicoSuperiorUniversitario
  | grado
  | posgradoTecnologico
  | posgradoAcademico
  | doctorado
  deriving DecidableEq, Repr

/-- Qué títulos da cada institución. Art. 118: las universidades y escuelas
politécnicas "podrán otorgar títulos de tercer nivel técnico-tecnológico
superior, técnico-tecnológico superior universitario, de grado y posgrado
tecnológico"; el posgrado académico les corresponde por el mismo artículo
(numeral 2, literal b). "Los institutos superiores técnicos y tecnológicos podrán
otorgar títulos de tercer nivel tecnológico superior"; los universitarios, además,
"los títulos de tercer nivel tecnológico superior universitario y posgrados
tecnológicos". Los conservatorios dan "títulos de tercer nivel en los campos de
las artes" y los universitarios, también, "los títulos de tercer nivel superior
universitario y posgrados en los campos de las artes" (I-2424). Art. 121: "Solo
las universidades y escuelas politécnicas cualificadas con calidad superior en
investigación" dan el PhD. `cualificada` es esa cualificación. -/
def puedeOtorgar (t : TipoDeInstitucion) (cualificada : Bool) : Titulo → Bool
  | .tecnologicoSuperior => true
  | .tecnologicoSuperiorUniversitario =>
      t == .universidadOPolitecnica || t == .institutoUniversitario ||
        t == .conservatorioUniversitario
  | .grado =>
      t == .universidadOPolitecnica || t == .conservatorio || t == .conservatorioUniversitario
  | .posgradoTecnologico =>
      t == .universidadOPolitecnica || t == .institutoUniversitario ||
        t == .conservatorioUniversitario
  | .posgradoAcademico => t == .universidadOPolitecnica || t == .conservatorioUniversitario
  | .doctorado => t == .universidadOPolitecnica && cualificada

/-- Solo las universidades cualificadas dan doctorados. -/
theorem doctorado_solo_en_cualificadas (t : TipoDeInstitucion) (c : Bool)
    (h : puedeOtorgar t c .doctorado = true) : t = .universidadOPolitecnica ∧ c = true := by
  cases t <;> cases c <;> simp_all [puedeOtorgar]

/-- La condición de universitario solo amplía: todo lo que da el instituto o el
conservatorio común lo da también el que tiene esa condición. -/
theorem universitario_amplia (c : Bool) (x : Titulo) :
    (puedeOtorgar .institutoTecnicoOTecnologico c x = true →
      puedeOtorgar .institutoUniversitario c x = true) ∧
    (puedeOtorgar .conservatorio c x = true →
      puedeOtorgar .conservatorioUniversitario c x = true) := by
  cases x <;> cases c <;> decide

/-- Art. 117: para ofrecer doctorados las universidades "deberán ser acreditadas
por el Consejo de Aseguramiento de la Calidad de la Educación Superior para este
fin". Art. 121: además, el doctorado se da "a un profesional con grado de
maestría académica". -/
def ingresoAlDoctorado (programaAcreditado universidadCualificada maestriaAcademica : Bool) :
    Bool :=
  programaAcreditado && puedeOtorgar .universidadOPolitecnica universidadCualificada .doctorado &&
    maestriaAcademica

/-- Art. 122: "No se reconocerá los títulos de doctor como terminales de pregrado
o habilitantes profesionales, o grados académicos de maestría o doctorado en el
nivel de grado." -/
def denominacionReconocida (nivelDeGrado seLlamaDoctorOMaestria : Bool) : Bool :=
  !(nivelDeGrado && seLlamaDoctorOMaestria)

/-! ## Arts. 126 a 128, 133 y 134: títulos y programas extranjeros -/

/-- Art. 126: los títulos extranjeros deben ser "comparables con uno de los grados
académicos o niveles de formación establecidos en la presente Ley" y haberse
otorgado "por instituciones de educación superior debidamente evaluadas,
acreditadas o su equivalente". Los doctorales y los "que pongan en riesgo la
salud, la vida y la seguridad de las personas" tienen requisitos adicionales. -/
def tituloExtranjeroReconocible (comparable institucionAcreditadaEnSuPais
    doctoralODeRiesgo cumpleRequisitosAdicionales : Bool) : Bool :=
  comparable && institucionAcreditadaEnSuPais &&
    (!doctoralODeRiesgo || cumpleRequisitosAdicionales)

/-- Art. 127: los estudios de educación continua "no podrán ser tomados en cuenta
para las titulaciones oficiales de grado y posgrado". Créditos que cuentan para
el título. -/
def creditosParaElTitulo (creditosDeCarrera _creditosDeEducacionContinua : Nat) : Nat :=
  creditosDeCarrera

/-- Art. 128: los cursos de instituciones extranjeras "deberán ser aprobados por el
Consejo de Educación Superior" y contarán "con el auspicio y validación académica
de una universidad o escuela politécnica del país". -/
def cursoExtranjeroValido (aprobadoPorElCES auspicioDeUniversidadNacional : Bool) : Bool :=
  aprobadoPorElCES && auspicioDeUniversidadNacional

/-- Art. 133: los programas conjuntos necesitan "un convenio especial, que debe ser
sometido a la aprobación y supervisión del Consejo de Educación Superior" y
"funcionarán únicamente en la sede matriz". "No se permitirá el funcionamiento
autónomo de instituciones superiores extranjeras". -/
def programaConExtranjeraPermitido (conjunto convenioAprobado enSedeMatriz : Bool) : Bool :=
  conjunto && convenioAprobado && enSedeMatriz

/-- Art. 134: la oferta de programas "es atribución exclusiva de las instituciones
legalmente autorizadas". "Se prohíbe el funcionamiento de instituciones que impartan
educación superior sean nacionales o extranjeras, sin sujetarse a los procedimientos
de creación o aprobación establecidos en esta ley."

Las que ya estaban autorizadas cuando empezó a regir la ley no pasaron por esos
procedimientos y siguen: el Art. 203 cuenta con universidades creadas por decreto o
"por convenio o acuerdo internacional", y la Disposición General Séptima (en la copia
después del Art. 211) reconoce a las creadas por acuerdos internacionales "que a la
entrada en vigencia de la presente ley funcionen en el país". -/
def puedeImpartirEducacionSuperior (autorizadaAntesDeEstaLey : Bool)
    (tipo : Constitucion.TipoIES) (acto : Constitucion.ActoDeCreacion) (i : InformesFavorables)
    (leyOResolucionExpedida : Bool) : Bool :=
  autorizadaAntesDeEstaLey || (leyOResolucionExpedida && puedeCrearse tipo acto i)

/-- Sin uno de los informes, una universidad nueva no puede funcionar aunque se haya
expedido la ley. La que ya estaba autorizada sigue sin ellos. -/
example : puedeImpartirEducacionSuperior false .universidadOPolitecnica .ley
      ⟨true, true, false⟩ true = false ∧
    puedeImpartirEducacionSuperior false .universidadOPolitecnica .ley
      ⟨true, true, true⟩ true = true ∧
    puedeImpartirEducacionSuperior true .universidadOPolitecnica .ley
      ⟨false, false, false⟩ false = true := by decide

/-! ## Art. 159: autonomía -/

/-- Art. 159: las instituciones "Gozarán de autonomía académica, administrativa,
financiera y orgánica", salvo los institutos técnicos y tecnológicos públicos, los
pedagógicos públicos, los conservatorios públicos que sean sede o estén adscritos
a otra institución y los institutos promovidos por universidades públicas, que
"podrán alcanzar autonomía administrativa, financiera y orgánica, previo el
cumplimiento de los requisitos establecidos en el reglamento". -/
inductive InstitucionDelArt159 where
  | universidadOPolitecnica
  | institutoTecnicoOTecnologicoPublico
  | institutoPedagogicoPublico
  | conservatorioPublico (sedeOAdscrito : Bool)
  | institutoPromovidoPorUniversidadPublica
  | institutoOConservatorioParticular
  deriving DecidableEq, Repr

/-- Art. 159: si la institución está en la lista de las que
nacen sin autonomía. -/
def exceptuadaDeAutonomia : InstitucionDelArt159 → Bool
  | .universidadOPolitecnica => false
  | .institutoTecnicoOTecnologicoPublico => true
  | .institutoPedagogicoPublico => true
  | .conservatorioPublico sedeOAdscrito => sedeOAdscrito
  | .institutoPromovidoPorUniversidadPublica => true
  | .institutoOConservatorioParticular => false

/-- Art. 159: autonomía administrativa, financiera y orgánica. La consigue también la
institución exceptuada que cumple los requisitos del reglamento. -/
def tieneAutonomiaAdministrativa (i : InstitucionDelArt159) (cumpleRequisitos : Bool) : Bool :=
  !exceptuadaDeAutonomia i || cumpleRequisitos

/-- Toda institución puede llegar a tenerla, y la universidad la tiene siempre. -/
theorem autonomia_alcanzable (i : InstitucionDelArt159) (r : Bool) :
    tieneAutonomiaAdministrativa i true = true ∧
      tieneAutonomiaAdministrativa .universidadOPolitecnica r = true := by
  simp [tieneAutonomiaAdministrativa, exceptuadaDeAutonomia]

end LeyesEcuador.EducacionSuperior
