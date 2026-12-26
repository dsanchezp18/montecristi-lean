import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.DerechosPoliticos

/-!
# Cogobierno, elecciones y referendo (Ley Orgánica de Educación Superior, Arts. 47, 47.1, 53.1, 55 a 58 y 60 a 64.1)

Autor: Daniel Sánchez

Quién vota para rector, cuánto pesa el voto de estudiantes y trabajadores, cómo
se reparten los puestos del órgano colegiado superior, con qué quórum decide,
el referendo y la remoción de las máximas autoridades.

Los techos de participación estudiantil son del 50 %: la Corte Constitucional,
en la sentencia 14-11-IN/20 (R.O.-S. 39, 18-II-2020), declaró inconstitucionales
el 25 % del Art. 57 y el 35 % del Art. 60 y fijó el texto que hoy rige. La ley
no da ningún porcentaje a los graduados.

Todos los porcentajes se calculan sobre el personal académico con derecho a
voto. Si ese cálculo no da una persona entera, el estamento tiene un
representante (I-2409). La alternancia de las listas es la del Art. 65 de la
Constitución (I-2410). El referendo lo convoca el rector (I-2411). En las
particulares, la solicitud del Consejo de Regentes para remover no necesita las
dos terceras partes del órgano colegiado (I-2412).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Arts. 55, 57 y 58: elección de rector y vicerrector -/

/-- Las universidades públicas, según cómo se designa a su rector. -/
inductive UniversidadPublica where
  | comun
  | fuerzasArmadas
  /-- Instituto de Altos Estudios Nacionales (IAEN). -/
  | altosEstudiosNacionales
  deriving DecidableEq, Repr

/-- Art. 55: la votación universal es la regla de las públicas, con dos
excepciones. En la Universidad de las Fuerzas Armadas la designación "se cumplirá
de acuerdo con sus normas constitutivas o estatutarias". En el IAEN, "Su rector
será designado por el Presidente de la República" (Art. 211, Disposición General
Novena, en la copia después de ese artículo). -/
def eligePorVotacionUniversal : UniversidadPublica → Bool
  | .comun => true
  | .fuerzasArmadas | .altosEstudiosNacionales => false

/-- Quién se presenta a votar en una universidad pública. -/
inductive Votante where
  | profesorOInvestigador (titular : Bool)
  | estudianteRegular (anioDeCarrera : Nat)
  | servidorOTrabajador (titular : Bool)
  | delegadoGremial
  deriving DecidableEq, Repr

/-- Art. 55: en las públicas la elección "se hará por votación universal,
directa, secreta y obligatoria de los profesores o las profesoras e
investigadores o investigadoras titulares, de los y las estudiantes regulares
legalmente matriculados a partir del segundo año de su carrera, y de las y los
servidores y trabajadores titulares, de conformidad con esta Ley. No se
permitirán delegaciones gremiales." La sentencia 14-21-IN/21 desestimó la
demanda contra la exclusión de los estudiantes de primer año. Donde no hay
votación universal, esta ley no da voto a nadie. -/
def votaParaRector (u : UniversidadPublica) (v : Votante) : Bool :=
  eligePorVotacionUniversal u &&
    match v with
    | .profesorOInvestigador titular => titular
    | .estudianteRegular anio => decide (2 ≤ anio)
    | .servidorOTrabajador titular => titular
    | .delegadoGremial => false

example : votaParaRector .comun (.estudianteRegular 1) = false ∧
    votaParaRector .comun (.estudianteRegular 2) = true ∧
    votaParaRector .comun (.profesorOInvestigador false) = false ∧
    votaParaRector .fuerzasArmadas (.profesorOInvestigador true) = false ∧
    votaParaRector .altosEstudiosNacionales (.profesorOInvestigador true) = false := by decide

/-- Porcentajes que fija el estatuto para el voto de cada estamento, contados
sobre el total del personal académico con derecho a voto. -/
structure PesoDelVoto where
  estudiantes : Nat
  servidores : Nat
  deriving DecidableEq, Repr

/-- Art. 57: el voto de los estudiantes "equivaldrá al porcentaje del 10% al
50% del total del personal académico con derecho a voto". Art. 58: el de
servidores y trabajadores "equivaldrá a un porcentaje entre el 1% y el 5% del
total del personal académico con derecho a voto". -/
def pesoValido (p : PesoDelVoto) : Bool :=
  decide (10 ≤ p.estudiantes ∧ p.estudiantes ≤ 50) &&
    decide (1 ≤ p.servidores ∧ p.servidores ≤ 5)

/-- Peso total de la elección si el voto académico pesa 100. -/
def PesoDelVoto.total (p : PesoDelVoto) : Nat := 100 + p.estudiantes + p.servidores

/-- Con cualquier estatuto válido, los profesores tienen más de la mitad del
peso total, los estudiantes menos de la tercera parte y los trabajadores menos
de la vigésima. -/
theorem los_profesores_deciden (p : PesoDelVoto) (h : pesoValido p = true) :
    p.total < 2 * 100 ∧ 3 * p.estudiantes < p.total ∧ 20 * p.servidores < p.total := by
  simp only [pesoValido, PesoDelVoto.total, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Antes de la sentencia 14-11-IN/20 el techo del Art. 57 era del 25 %. Un
estatuto con 26 % habría sido inválido y hoy es válido. -/
example : pesoValido ⟨26, 1⟩ = true ∧ pesoValido ⟨50, 5⟩ = true ∧
    pesoValido ⟨51, 5⟩ = false ∧ pesoValido ⟨9, 1⟩ = false ∧
    pesoValido ⟨10, 0⟩ = false ∧ pesoValido ⟨10, 6⟩ = false := by decide

/-- Art. 56: las listas para rector, vicerrectores y representantes se integran
"respetando la alternancia, la paridad de género, igualdad de oportunidades y
equidad conforme a la Constitución" (I-2410). -/
def listaDeCogobiernoValida (l : List Constitucion.Sexo) : Bool :=
  Constitucion.alternadaYSecuencial l

/-- Órganos que intervienen en la elección en una institución particular. -/
inductive OrganoElector where
  | colegiadoSuperior
  | consejoDeRegentes
  deriving DecidableEq, Repr

/-- Los tres mecanismos del Art. 55 para las particulares que no hacen elección
universal. -/
inductive MecanismoDeTerna where
  | ternaDelColegiadoALosRegentes
  | ternaDeLosRegentesAlColegiado
  | ternaDeLosRegentesEnConsulta
  deriving DecidableEq, Repr

/-- Art. 55: quién propone y quién elige. Mecanismo 1: "El Órgano Colegiado
Superior presentará al Consejo de Regentes una terna de candidatos, de la cual
éste elige". Mecanismo 2: "El Consejo de Regentes propondrá al Órgano Colegiado
Superior, una terna de candidatos de la cual el Órgano Colegiado Superior
elige". Mecanismo 3: los regentes presentan la terna "en consulta" y, si no hay
conformidad, deben "sustituirlos en una nueva terna de la cual el Consejo de
Regentes elige". -/
def proponeYElige : MecanismoDeTerna → OrganoElector × OrganoElector
  | .ternaDelColegiadoALosRegentes => (.colegiadoSuperior, .consejoDeRegentes)
  | .ternaDeLosRegentesAlColegiado => (.consejoDeRegentes, .colegiadoSuperior)
  | .ternaDeLosRegentesEnConsulta => (.consejoDeRegentes, .consejoDeRegentes)

/-- El Consejo de Regentes interviene en los tres mecanismos y elige en dos. -/
theorem regentes_siempre_intervienen (m : MecanismoDeTerna) :
    (proponeYElige m).1 = .consejoDeRegentes ∨ (proponeYElige m).2 = .consejoDeRegentes := by
  cases m <;> decide

/-! ## Art. 47.1: Consejo de Regentes -/

/-- Art. 47.1: las instituciones particulares pueden tener un Consejo de
Regentes "integrado por un mínimo de cinco y máximo de siete miembros". Los
promotores o fundadores pueden integrarlo "siempre que su representación no
supere el número de dos integrantes". Art. 55: "En ningún caso el rector o
rectora y vicerrectora o vicerrector podrá formar parte integrante del Consejo
de Regentes." -/
def consejoDeRegentesValido (particular : Bool) (miembros promotores : Nat)
    (incluyeRectorOVicerrector : Bool) : Bool :=
  particular && decide (5 ≤ miembros ∧ miembros ≤ 7) && decide (promotores ≤ 2) &&
    decide (promotores ≤ miembros) && !incluyeRectorOVicerrector

/-- Los promotores nunca son mayoría en el Consejo de Regentes. -/
theorem promotores_sin_mayoria (e r : Bool) (m p : Nat)
    (h : consejoDeRegentesValido e m p r = true) : Constitucion.mayoriaAbsoluta p m = false := by
  simp only [consejoDeRegentesValido, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, _⟩, _⟩ := h
  simp [Constitucion.mayoriaAbsoluta]
  omega

/-! ## Arts. 47, 53.1, 60 y 62: puestos en los órganos colegiados -/

/-- Miembros de un órgano colegiado. `academicos` es el personal académico con
derecho a voto, sin rector ni vicerrectores, que es la base de los
porcentajes. -/
structure OrganoColegiado where
  academicos : Nat
  estudiantes : Nat
  servidores : Nat
  autoridadesAcademicas : Nat
  deriving DecidableEq, Repr

/-- Art. 60: la participación estudiantil "será del 25% al 50% del total del
personal académico con derecho a voto, exceptuándose al rector o rectora,
vicerrector o vicerrectora y vicerrectores o vicerrectoras de esta
contabilización". Art. 47: el estamento de menor proporción debe estar
representado "al menos por una persona" (I-2409). -/
def puestosEstudiantilesValidos (o : OrganoColegiado) : Bool :=
  decide (o.academicos * 25 ≤ o.estudiantes * 100 ∧ o.estudiantes * 100 ≤ o.academicos * 50) ||
    decide (o.estudiantes = 1 ∧ o.academicos < 2)

/-- Art. 62: la participación de servidores y trabajadores "será equivalente a
un porcentaje del 1% al 5% del total del personal académico con derecho a
voto". Art. 47: al menos "una persona" (I-2409). -/
def puestosDeServidoresValidos (o : OrganoColegiado) : Bool :=
  decide (o.academicos ≤ o.servidores * 100 ∧ o.servidores * 100 ≤ o.academicos * 5) ||
    decide (o.servidores = 1 ∧ o.academicos < 20)

/-- Art. 53.1: las autoridades académicas participan "con voz y voto, en un
porcentaje inferior al de los representantes de docentes". -/
def autoridadesEnMinoria (o : OrganoColegiado) : Bool :=
  decide (o.autoridadesAcademicas < o.academicos)

def integracionValida (o : OrganoColegiado) : Bool :=
  puestosEstudiantilesValidos o && puestosDeServidoresValidos o && autoridadesEnMinoria o

/-- Con dos o más académicos siempre hay un número entero de estudiantes dentro
del rango del Art. 60. -/
theorem siempre_hay_cupo_estudiantil (a s d : Nat) (h : 2 ≤ a) :
    puestosEstudiantilesValidos ⟨a, a / 2, s, d⟩ = true := by
  simp only [puestosEstudiantilesValidos, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- El 5 % no llega a una persona si hay menos de veinte académicos, y los
servidores solo pasan de un representante si hay al menos cuarenta. -/
theorem dos_servidores_piden_cuarenta (o : OrganoColegiado)
    (h : puestosDeServidoresValidos o = true) (h2 : 2 ≤ o.servidores) : 40 ≤ o.academicos := by
  simp only [puestosDeServidoresValidos, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- Desde tres representantes académicos, estudiantes y servidores juntos no
los igualan. -/
theorem academicos_superan_a_los_demas (o : OrganoColegiado) (h : integracionValida o = true)
    (h3 : 3 ≤ o.academicos) : o.estudiantes + o.servidores < o.academicos := by
  simp only [integracionValida, puestosEstudiantilesValidos, puestosDeServidoresValidos,
    autoridadesEnMinoria, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- Con doce académicos: de tres a seis estudiantes y un servidor. Siete
estudiantes o dos servidores no caben. -/
example : integracionValida ⟨12, 3, 1, 4⟩ = true ∧ integracionValida ⟨12, 6, 1, 4⟩ = true ∧
    integracionValida ⟨12, 7, 1, 4⟩ = false ∧ integracionValida ⟨12, 2, 1, 4⟩ = false ∧
    integracionValida ⟨12, 6, 2, 4⟩ = false ∧ integracionValida ⟨12, 6, 0, 4⟩ = false ∧
    integracionValida ⟨12, 6, 1, 12⟩ = false := by decide

/-- Lo que trata el órgano en una sesión. -/
inductive AsuntoDelOrgano where
  | academico
  | administrativo
  deriving DecidableEq, Repr

/-- Art. 47: "Para el tratamiento de asuntos administrativos se integrarán a
este órgano los representantes de los servidores y trabajadores." Art. 62: sus
representantes "no participarán en las decisiones de carácter académico". -/
def integrantesConVoto (o : OrganoColegiado) (otrasAutoridades : Nat) : AsuntoDelOrgano → Nat
  | .academico => o.academicos + o.estudiantes + o.autoridadesAcademicas + otrasAutoridades
  | .administrativo =>
      o.academicos + o.estudiantes + o.autoridadesAcademicas + otrasAutoridades + o.servidores

/-- Art. 61: "Acreditar un promedio de calificaciones equivalente a muy bueno",
"Haber aprobado al menos el cincuenta por ciento de la malla curricular" y
"Presentar un plan de trabajo para la dignidad materia de la candidatura". Son
mínimos: cada institución puede pedir más. -/
def requisitosRepresentanteEstudiantil (promedioMuyBueno : Bool)
    (creditosAprobados creditosDeLaMalla : Nat) (planDeTrabajo : Bool) : Bool :=
  promedioMuyBueno && Constitucion.alMenos 50 100 creditosAprobados creditosDeLaMalla &&
    planDeTrabajo

/-- Art. 60: para las representaciones estudiantiles "procederá la reelección,
consecutivamente o no, por una sola vez". -/
def representanteEstudiantilReelegible (periodosPrevios : Nat) : Bool :=
  decide (periodosPrevios ≤ 1)

/-! ## Art. 63: quórum y nulidad -/

/-- Art. 63: hace falta "un quórum de más de la mitad de sus integrantes". Las
resoluciones se toman por la mayoría que fije el estatuto, y las decisiones de
los órganos "que no estén integrados de conformidad con esta Ley serán nulas y
no tendrán efecto jurídico alguno". Los servidores integran el órgano solo "Para el
tratamiento de asuntos administrativos" (Art. 47) y "no participarán en las
decisiones de carácter académico" (Art. 62): su falta anula una decisión
administrativa y no una académica (I-2435). El quórum se
mide sobre quienes integran el órgano para ese asunto. `otrasAutoridades` son el
rector y los vicerrectores. -/
def decisionDelOrganoValida (o : OrganoColegiado) (otrasAutoridades presentes : Nat)
    (asunto : AsuntoDelOrgano) (mayoriaDelEstatuto : Bool) : Bool :=
  let integrantes := integrantesConVoto o otrasAutoridades asunto
  puestosEstudiantilesValidos o && autoridadesEnMinoria o &&
    (asunto == .academico || puestosDeServidoresValidos o) &&
    decide (presentes ≤ integrantes) && Constitucion.mayoriaAbsoluta presentes integrantes &&
    mayoriaDelEstatuto

/-- Una votación unánime no salva la decisión de un órgano sin estudiantes. -/
theorem sin_estudiantes_todo_es_nulo (a s d otras n : Nat) (asunto : AsuntoDelOrgano)
    (h : 0 < a) : decisionDelOrganoValida ⟨a, 0, s, d⟩ otras n asunto true = false := by
  have : puestosEstudiantilesValidos ⟨a, 0, s, d⟩ = false := by
    simp [puestosEstudiantilesValidos]
    omega
  simp [decisionDelOrganoValida, this]

/-- Con 23 integrantes hacen falta 12 presentes, y con 22 también. No pueden estar
presentes más de los que integran el órgano. -/
example : decisionDelOrganoValida ⟨12, 6, 1, 4⟩ 0 12 .administrativo true = true ∧
    decisionDelOrganoValida ⟨12, 6, 1, 4⟩ 0 11 .administrativo true = false ∧
    decisionDelOrganoValida ⟨12, 6, 1, 3⟩ 0 11 .administrativo true = false ∧
    decisionDelOrganoValida ⟨12, 6, 1, 4⟩ 0 50 .administrativo true = false := by decide

/-- Sin representante de los servidores, el órgano decide lo académico y no lo
administrativo. -/
example : decisionDelOrganoValida ⟨12, 6, 0, 4⟩ 0 22 .academico true = true ∧
    decisionDelOrganoValida ⟨12, 6, 0, 4⟩ 0 22 .administrativo true = false := by decide

/-! ## Arts. 64 y 64.1: referendo y remoción -/

/-- Art. 64: el referendo sirve "para consultar asuntos trascendentales de la
institución por convocatoria del rector o rectora del máximo órgano colegiado
superior; su resultado será de cumplimiento obligatorio e inmediato"
(I-2411). -/
def referendoObliga (asuntoTrascendental convocadoPorElRector : Bool) : Bool :=
  asuntoTrascendental && convocadoPorElRector

/-- Art. 64.1: las dos únicas causales. -/
structure CausalDeRemocion where
  /-- Art. 64.1: "Haber reincidido en faltas muy graves debidamente determinadas por el
  Consejo de Educación Superior". -/
  reincidioEnFaltasMuyGraves : Bool
  /-- Art. 64.1: "Haber incumplido injustificadamente las medidas urgentes dispuestas por
  la Comisión de Intervención, de ser el caso". -/
  incumplioMedidasUrgentes : Bool
  deriving DecidableEq, Repr

/-- Art. 64.1: el Consejo de Educación Superior remueve "previa solicitud de al
menos las dos terceras partes del órgano colegiado superior, únicamente en los
siguientes casos". La solicitud, "en el caso de las instituciones de educación
superior particulares, podrá ser presentada por el Consejo de Regentes"
(I-2412). -/
def remocionProcede (particular solicitanLosRegentes : Bool) (votosDelColegiado miembros : Nat)
    (c : CausalDeRemocion) : Bool :=
  (Constitucion.alMenos 2 3 votosDelColegiado miembros || (particular && solicitanLosRegentes)) &&
    (c.reincidioEnFaltasMuyGraves || c.incumplioMedidasUrgentes)

/-- Sin causal no hay remoción, aunque la pida todo el órgano colegiado. -/
theorem sin_causal_no_hay_remocion (p r : Bool) (m : Nat) :
    remocionProcede p r m m ⟨false, false⟩ = false := by simp [remocionProcede]

/-- En una universidad pública, los regentes no sustituyen a las dos terceras
partes: con 15 de 23 votos no alcanza y con 16 sí. -/
example : remocionProcede false true 15 23 ⟨true, false⟩ = false ∧
    remocionProcede false true 16 23 ⟨true, false⟩ = true ∧
    remocionProcede true true 0 23 ⟨true, false⟩ = true := by decide

end LeyesEcuador.EducacionSuperior
