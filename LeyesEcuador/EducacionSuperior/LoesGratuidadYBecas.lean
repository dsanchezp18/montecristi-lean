import LeyesEcuador.Basico
import LeyesEcuador.CodigoFuncionJudicial.CofjAbogacia
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Educacion

/-!
# Gratuidad, ingreso, matrículas y becas (Ley Orgánica de Educación Superior, Arts. 73, 77, 80 a 84, 87 y 89)

Autor: Daniel Sánchez

Quién estudia gratis en la universidad pública, qué cubre la gratuidad, cuándo
se pierde, cuántas veces se puede repetir una materia, quién puede tener beca y
qué se hace con los excedentes de una universidad particular.

La gratuidad exige matricularse en al menos el 60 % de las materias del
período, contando también las que se repiten (I-2416). Se pierde para siempre
al reprobar el 30 % de la malla de la carrera; el modelo mide ese porcentaje
sobre el total de la malla y no sobre lo cursado hasta la fecha (I-2417). La
tercera matrícula es excepcional y la segunda no (I-2418). La condición de
cumplir requisitos académicos para la beca se lee solo para los jóvenes en
acogimiento institucional (I-2419). El puntaje ya incluye la acción afirmativa
y los empates quedan sin resolver (I-2432).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. El literal d del Art. 80 lo sustituyó la ley
del R.O.-2S. 261, 9-IV-2026. El segundo inciso del Art. 77 lo sustituyó la ley
del R.O.-7S. 382, 2-X-2026, que es posterior a la copia: su texto está en
`data/reformas/loes.txt` (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Arts. 81 a 83: ingreso -/

/-- Art. 82: para ingresar se requiere "Poseer título de bachiller o su
equivalente" y, "En el caso de las instituciones de educación superior públicas,
haber cumplido los requisitos normados por el Sistema de Nivelación y Admisión".
En la Universidad de las Artes, los conservatorios y los institutos de artes se
pide "el título de bachiller en artes"; quien no lo tenga "rendirá un examen de
suficiencia". -/
def puedeIngresar (publica deArtes bachiller cumpleAdmision bachillerEnArtes
    aproboSuficiencia : Bool) : Bool :=
  bachiller && (!publica || cumpleAdmision) && (!deArtes || bachillerEnArtes || aproboSuficiencia)

/-- Art. 81: "Las y los aspirantes que obtengan los mejores puntajes accederán a la
carrera de su elección en función de la oferta disponible". Accede quien tiene
por delante menos aspirantes que cupos. `otros` son los puntajes de los demás
aspirantes a esa carrera, con la acción afirmativa ya sumada. El artículo no dice
quién va primero en un empate: aquí el empatado no cuenta como delante y un empate
en el último cupo queda sin resolver (I-2432). -/
def accedePorPuntaje (otros : List Nat) (puntaje cupos : Nat) : Bool :=
  decide ((otros.filter (fun p => puntaje < p)).length < cupos)

/-- Un puntaje mayor nunca perjudica. -/
theorem mejor_puntaje_no_perjudica (otros : List Nat) (p q cupos : Nat) (h : p ≤ q)
    (hp : accedePorPuntaje otros p cupos = true) : accedePorPuntaje otros q cupos = true := by
  simp only [accedePorPuntaje, decide_eq_true_eq] at *
  have : (otros.filter (fun x => q < x)).length ≤ (otros.filter (fun x => p < x)).length := by
    clear hp
    induction otros with
    | nil => simp
    | cons x xs ih =>
        by_cases hq : q < x
        · have hp' : p < x := by omega
          simp [hq, hp', ih]
        · by_cases hp' : p < x
          · simp [hq, hp']; omega
          · simp [hq, hp', ih]
  omega

/-- Art. 83: son estudiantes regulares "quienes previo el cumplimiento de los
requisitos establecidos en esta ley, se encuentren legalmente matriculados". -/
def esEstudianteRegular (cumplioRequisitos legalmenteMatriculado : Bool) : Bool :=
  cumplioRequisitos && legalmenteMatriculado

/-! ## Art. 80: gratuidad -/

/-- Art. 80, literal d: "El Estado, por concepto de gratuidad, financiará una
sola carrera de tercer nivel." Situación de quien ya tuvo gratuidad en otra
carrera, con las excepciones del literal. -/
inductive CarreraPrevia where
  | ninguna
  /-- Cambio de carrera, "cuyas materias puedan ser revalidadas". -/
  | cambioConMateriasRevalidables
  /-- Carreras "de tercer nivel tecnológico superior universitario sucesivas y
  dentro del mismo campo de conocimiento". -/
  | tecnologicoUniversitarioSucesivoMismoCampo
  /-- Titulados "en carreras técnicas y tecnológicas cuyas materias puedan ser
  homologadas al tercer nivel tecnológico superior universitario o tercer nivel
  de grado, dentro del mismo campo de conocimiento". -/
  | tituloTecnicoHomologableMismoCampo
  | otraSinExcepcion
  deriving DecidableEq, Repr

/-- Art. 80, literal d: las tres excepciones a la regla de "una sola carrera de
tercer nivel". -/
def carreraFinanciable : CarreraPrevia → Bool
  | .otraSinExcepcion => false
  | _ => true

/-- Art. 80, literal a: "se matriculen en por lo menos el sesenta por ciento de
todas las materias o créditos que permite su malla curricular en cada período,
ciclo o nivel" (I-2416). -/
def cargaSuficiente (matriculadas permitidasEnElPeriodo : Nat) : Bool :=
  decide (0 < permitidasEnElPeriodo) &&
    Constitucion.alMenos 60 100 matriculadas permitidasEnElPeriodo

/-- Art. 80, literal h: "Se pierde de manera definitiva la gratuidad, si un
estudiante regular reprueba, en términos acumulativos, el treinta por ciento de
las materias o créditos de su malla curricular cursada". La base es la malla
completa de la carrera (I-2417). -/
def pierdeLaGratuidad (reprobadas malla : Nat) : Bool :=
  decide (0 < malla) && Constitucion.alMenos 30 100 reprobadas malla

/-- Lo que se comprueba de un estudiante para la gratuidad de un período. -/
structure SituacionDelEstudiante where
  institucionPublica : Bool
  nivel : Constitucion.NivelEducativo
  regular : Bool
  matriculadas : Nat
  permitidasEnElPeriodo : Nat
  carreraPrevia : CarreraPrevia
  reprobadasAcumuladas : Nat
  mallaDeLaCarrera : Nat
  deriving DecidableEq, Repr

/-- Art. 80: "Se garantiza la gratuidad de la educación superior pública hasta
el tercer nivel", con las condiciones de los literales a, d y h. -/
def tieneGratuidad (e : SituacionDelEstudiante) : Bool :=
  e.institucionPublica && Constitucion.gratuitaEnPublica e.nivel && e.regular &&
    cargaSuficiente e.matriculadas e.permitidasEnElPeriodo &&
    carreraFinanciable e.carreraPrevia &&
    !pierdeLaGratuidad e.reprobadasAcumuladas e.mallaDeLaCarrera

/-- Art. 80, literal b: la gratuidad "será también para los y las estudiantes
que se inscriban en el nivel preuniversitario, prepolitécnico o su equivalente,
bajo los parámetros del Sistema de Nivelación y Admisión". -/
def nivelacionGratuita (institucionPublica cumpleParametrosDelSistema : Bool) : Bool :=
  institucionPublica && cumpleParametrosDelSistema

/-- Art. 80, literal c: "No se cubrirán las segundas ni terceras matrículas,
tampoco las consideradas especiales o extraordinarias". Si una materia concreta
es gratuita; `vez` es 1 en la primera matrícula. -/
def materiaGratuita (e : SituacionDelEstudiante) (vez : Nat) (especialOExtraordinaria : Bool) :
    Bool :=
  tieneGratuidad e && decide (vez = 1) && !especialOExtraordinaria

/-- Un estudiante de primera carrera con seis materias por período y una malla
de cincuenta. -/
def estudianteDePrimeraCarrera : SituacionDelEstudiante where
  institucionPublica := true
  nivel := .tercero
  regular := true
  matriculadas := 6
  permitidasEnElPeriodo := 6
  carreraPrevia := .ninguna
  reprobadasAcumuladas := 0
  mallaDeLaCarrera := 50

/-- De seis materias hay que tomar cuatro; de cincuenta se pueden reprobar
catorce y con la decimoquinta se pierde la gratuidad. -/
example : tieneGratuidad { estudianteDePrimeraCarrera with matriculadas := 4 } = true ∧
    tieneGratuidad { estudianteDePrimeraCarrera with matriculadas := 3 } = false ∧
    tieneGratuidad { estudianteDePrimeraCarrera with reprobadasAcumuladas := 14 } = true ∧
    tieneGratuidad { estudianteDePrimeraCarrera with reprobadasAcumuladas := 15 } = false ∧
    tieneGratuidad { estudianteDePrimeraCarrera with nivel := .cuarto } = false := by decide

/-- La base del 30 % cambia el resultado. Quien reprobó una de las tres
materias que ha cursado conserva la gratuidad si se mide sobre la malla de
cincuenta, y la perdería para siempre si se midiera sobre lo cursado
(I-2417). -/
theorem la_base_del_treinta_importa :
    pierdeLaGratuidad 1 50 = false ∧ pierdeLaGratuidad 1 3 = true := by decide

/-- La pérdida es definitiva: con la misma malla, quien ya la perdió no la
recupera por reprobar más ni por aprobar después, porque lo reprobado solo se
acumula. -/
theorem perdida_definitiva (r r' malla : Nat) (h : pierdeLaGratuidad r malla = true)
    (hr : r ≤ r') : pierdeLaGratuidad r' malla = true := by
  simp only [pierdeLaGratuidad, Constitucion.alMenos, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Lo que una institución puede querer cobrar. -/
inductive Rubro where
  | matriculaYEscolaridad
  | elaboracionYAprobacionDeTesis
  | laboratoriosBibliotecasInformaticaEIdiomas
  | derechosDeGradoYTitulo
  deriving DecidableEq, Repr

/-- Art. 80, literal e: la gratuidad cubre "los rubros relacionados con la
primera matrícula y la escolaridad" y los de la tesis de grado. Literal f: "Se
prohíbe el cobro de rubros por utilización de laboratorios, bibliotecas, acceso
a servicios informáticos e idiomas". Art. 73: "No se cobrará monto alguno por
los derechos de grado o el otorgamiento del título académico." El literal f se
aplica a las instituciones públicas, de las que trata el Art. 80; `gratuidad`
dice si el estudiante la conserva para lo que se cobra. -/
def cobroPermitido (publica gratuidad : Bool) : Rubro → Bool
  | .matriculaYEscolaridad => !(publica && gratuidad)
  | .elaboracionYAprobacionDeTesis => !(publica && gratuidad)
  | .laboratoriosBibliotecasInformaticaEIdiomas => !publica
  | .derechosDeGradoYTitulo => false

/-- El título no se cobra en ninguna institución, pública o particular. -/
theorem titulo_nunca_se_cobra (p g : Bool) :
    cobroPermitido p g .derechosDeGradoYTitulo = false := rfl

/-! ## Arts. 84 y 87: matrículas y graduación -/

/-- Art. 84: "Solamente en casos establecidos excepcionalmente en la normativa
interna, un estudiante podrá matricularse hasta por tercera ocasión en una misma
materia o en el mismo ciclo, curso o nivel académico" (I-2418). -/
def matriculaPermitida (vez : Nat) (casoExcepcional : Bool) : Bool :=
  decide (1 ≤ vez ∧ vez ≤ 2) || (decide (vez = 3) && casoExcepcional)

/-- No hay cuarta matrícula, ni con excepción. -/
theorem sin_cuarta_matricula (vez : Nat) (e : Bool) (h : 4 ≤ vez) :
    matriculaPermitida vez e = false := by
  have h1 : decide (1 ≤ vez ∧ vez ≤ 2) = false := by simp; omega
  have h2 : decide (vez = 3) = false := by simp; omega
  simp [matriculaPermitida, h1, h2]

/-- Repetir una materia está permitido, pero nunca es gratuito. -/
theorem repetir_se_paga (e : SituacionDelEstudiante) (vez : Nat) (x : Bool) (h : 2 ≤ vez) :
    materiaGratuita e vez x = false := by
  have : decide (vez = 1) = false := by simp; omega
  simp [materiaGratuita, this]

/-- El servicio previo al grado, según la carrera. -/
inductive ServicioPrevioAlGrado where
  | aLaComunidad (acreditado : Bool)
  /-- Carrera de Derecho: el año de asistencia legal gratuita o su exoneración. -/
  | enDerecho (e : CodigoFuncionJudicial.Egresado)
  deriving DecidableEq, Repr

/-- Art. 87: "Como requisito previo a la obtención del grado académico, los y las
estudiantes deberán acreditar servicios a la comunidad mediante programas,
proyectos de vinculación con la sociedad, prácticas o pasantías
preprofesionales". En derecho "se estará a lo dispuesto en el Código Orgánico
de la Función Judicial", cuya regla está en
`CodigoFuncionJudicial.puedeObtenerElTitulo`. -/
def puedeGraduarse (mallaAprobada : Bool) : ServicioPrevioAlGrado → Bool
  | .aLaComunidad acreditado => mallaAprobada && acreditado
  | .enDerecho e => mallaAprobada && CodigoFuncionJudicial.puedeObtenerElTitulo e

/-- En derecho hace falta el año de asistencia legal con evaluación satisfactoria, o
dos años en un consultorio jurídico gratuito. -/
example : puedeGraduarse true (.aLaComunidad false) = false ∧
    puedeGraduarse true (.enDerecho ⟨true, true, 0, 0⟩) = true ∧
    puedeGraduarse true (.enDerecho ⟨true, false, 0, 0⟩) = false ∧
    puedeGraduarse true (.enDerecho ⟨false, false, 2, 0⟩) = true := by decide

/-! ## Art. 77: becas -/

/-- Art. 77: "becas completas, o su equivalente en ayudas económicas a por lo
menos el 10% del número de estudiantes regulares". -/
def programaDeBecasSuficiente (becarios estudiantesRegulares : Nat) : Bool :=
  Constitucion.alMenos 10 100 becarios estudiantesRegulares

/-- Con 1.001 estudiantes hacen falta 101 becas. -/
example : programaDeBecasSuficiente 100 1000 = true ∧
    programaDeBecasSuficiente 100 1001 = false ∧
    programaDeBecasSuficiente 101 1001 = true := by decide

/-- Art. 77: las universidades que operan bajo convenios internacionales
"destinarán al menos el veinticinco (25%) por ciento de la asignación estatal,
para transferencias directas a estudiantes". -/
def transferenciasPorConvenioSuficientes (transferido asignacionEstatal : Centavos) : Bool :=
  Constitucion.alMenos 25 100 transferido asignacionEstatal

/-- Los grupos que enumera el segundo inciso del Art. 77, según la reforma del
2-X-2026. -/
inductive GrupoBeneficiario where
  | sinRecursosSuficientes
  | altoPromedioYDistincion
  | deportistaDeAltoRendimiento
  | emprendimientoInnovador
  | personaConDiscapacidad
  | victimaDeReclutamiento
  | puebloONacionalidad
  | ecuatorianoEnElExterior
  | migranteRetornadoODeportado
  | jovenEnAcogimientoInstitucional
  deriving DecidableEq, Repr

/-- Art. 77: serán beneficiarios, entre otros, "las niñas, niños y adolescentes
víctimas de reclutamiento, uso o utilización" y "los jóvenes en acogimiento
institucional previo a su ingreso al sistema de educación superior, siempre que
cumplan los requisitos académicos establecidos por cada institución" (I-2419).
Ser beneficiario posible no asegura la beca: cada institución selecciona. -/
def beneficiarioPosible (g : GrupoBeneficiario) (cumpleRequisitosAcademicos : Bool) : Bool :=
  g != .jovenEnAcogimientoInstitucional || cumpleRequisitosAcademicos

/-- Art. 77: "Estos últimos recibirán becas totales durante todo su ciclo
académico, mediante programas de acción afirmativa." Son los jóvenes en
acogimiento institucional. -/
def becaTotalAsegurada (g : GrupoBeneficiario) (cumpleRequisitosAcademicos : Bool) : Bool :=
  g == .jovenEnAcogimientoInstitucional && cumpleRequisitosAcademicos

/-- Solo un grupo tiene la beca total asegurada. -/
theorem unico_grupo_con_beca_total (g : GrupoBeneficiario) (c : Bool)
    (h : becaTotalAsegurada g c = true) :
    g = .jovenEnAcogimientoInstitucional ∧ beneficiarioPosible g c = true := by
  cases g <;> cases c <;> simp_all [becaTotalAsegurada, beneficiarioPosible]

/-! ## Art. 89: excedentes de las particulares -/

/-- Art. 89: "En caso de haber excedentes en sus estados financieros, éstos serán
destinados a incrementar su patrimonio institucional." Lo que falta por
destinar, en centavos. "La sanción no exime a la institución de educación
superior de la obligación de destinar los excedentes": por eso no depende de si
ya fue sancionada. -/
def excedentePorDestinar (ingresos gastos destinadoAlPatrimonio : Nat) (_yaSancionada : Bool) :
    Nat :=
  ingresos - gastos - destinadoAlPatrimonio

/-- Art. 89: "Comprobado el incumplimiento de esta disposición, el Consejo de
Educación Superior, podrá aplicar una o más de las sanciones establecidas en el
artículo 161 de esta Ley." -/
def sancionablePorExcedentes (ingresos gastos destinadoAlPatrimonio : Nat) : Bool :=
  decide (0 < excedentePorDestinar ingresos gastos destinadoAlPatrimonio false)

/-- La única forma de no quedar expuesta a la sanción es destinar todo el
excedente al patrimonio. Es la consecuencia del Art. 352 de la Constitución:
una institución de educación superior no puede lucrar, tenga o no fondos
públicos. -/
theorem todo_el_excedente_al_patrimonio (i g d : Nat) (publicos : Bool) :
    (sancionablePorExcedentes i g d = false ↔ i ≤ g + d) ∧
      Constitucion.lucroPermitido true publicos = false := by
  refine ⟨?_, by simp [Constitucion.lucroPermitido]⟩
  unfold sancionablePorExcedentes excedentePorDestinar
  constructor
  · intro h
    have := of_decide_eq_false h
    omega
  · intro h
    exact decide_eq_false (by omega)

end LeyesEcuador.EducacionSuperior
