import LeyesEcuador.LOSEP.Ingreso

/-!
# Ingreso y concursos docentes (LOEI, Arts. 164 a 169, 173 a 175, 177 a 180, 182 a 184, 194 y Disposición General Séptima)

Autor: Daniel Sánchez

Quién puede ingresar a la carrera educativa pública, qué impide el ingreso, los plazos del concurso y
las reglas de los cargos directivos. La ley distingue entre "plazo" y "término": los días de los Arts.
173, 175 y 178 son de plazo y los del Art. 179 son de término, es decir, hábiles.
-/

namespace LeyesEcuador.Educacion

/-! ## Arts. 166 y 167: requisitos y prohibiciones -/

/-- Puesto docente al que se aspira. -/
inductive PuestoDocente where
  | general
  | interculturalBilingue
  | artesCulturaYPatrimonio
  deriving Repr, DecidableEq

/-- Lo que se comprueba de un aspirante a la carrera educativa pública (Art. 166). -/
structure AspiranteDocente where
  edad : Nat
  /-- Ecuatoriano, o extranjero que cumple las condiciones de la LOSEP y de esta ley. -/
  nacionalidadAdmitida : Bool
  tituloSuperiorRegistrado : Bool
  constaComoCandidatoApto : Bool
  ganoElConcurso : Bool
  dominaIdiomaAncestral : Bool
  tituloArtisticoOTrayectoria : Bool
  superaEvaluacionPsicologica : Bool
  /-- Alguna causa del Art. 167. -/
  incursoEnProhibicion : Bool
  deriving Repr, DecidableEq

/-- Art. 166, literales e y f: en la educación bilingüe "el o la docente debe acreditar el dominio de un
idioma ancestral o dialecto, según corresponda"; en artes, "título de tercer nivel de grado o de nivel
técnico - tecnológico en una rama de especialidad artística, o reconocimiento de trayectoria". -/
def cumpleRequisitoDelPuesto (p : PuestoDocente) (a : AspiranteDocente) : Bool :=
  match p with
  | .general => true
  | .interculturalBilingue => a.dominaIdiomaAncestral
  | .artesCulturaYPatrimonio => a.tituloArtisticoOTrayectoria

/-- Art. 166: hay que "Ser ecuatoriano mayor de 18 años" (I-901), "Poseer uno de los títulos señalados
en esta Ley", "Constar en el registro de candidatos aptos", "Participar y ganar los correspondientes
concursos de méritos y oposición", "Superar las evaluaciones psicológicas acreditadas por el Sistema
Nacional de Salud" y no estar en ninguna prohibición. La trayectoria artística no reemplaza el título
superior que pide el literal b (I-2305). El año rural del literal i es una obligación de quien
ingresa y no un requisito previo (I-2306). Es el ingreso ordinario: el bachiller con experiencia en
docencia artística tiene otra vía en `puedeIngresarComoBachillerArtista`. -/
def puedeIngresarALaCarrera (p : PuestoDocente) (a : AspiranteDocente) : Bool :=
  decide (18 ≤ a.edad) && a.nacionalidadAdmitida && a.tituloSuperiorRegistrado &&
    a.constaComoCandidatoApto && a.ganoElConcurso && cumpleRequisitoDelPuesto p a &&
    a.superaEvaluacionPsicologica && !a.incursoEnProhibicion

/-- Nadie ingresa por el Art. 166 sin ganar el concurso, y quien lo ganó cumple el literal h del
Art. 5 de la LOSEP para un cargo de carrera. -/
theorem ingreso_exige_concurso (p : PuestoDocente) (a : AspiranteDocente)
    (h : puedeIngresarALaCarrera p a = true) :
    a.ganoElConcurso = true ∧ LOSEP.cumpleLiteralH .carrera a.ganoElConcurso = true := by
  simp only [puedeIngresarALaCarrera, Bool.and_eq_true] at h
  have hg : a.ganoElConcurso = true := h.1.1.1.2
  exact ⟨hg, by simp [LOSEP.cumpleLiteralH, hg]⟩

/-- Un artista con trayectoria reconocida y sin título superior no ingresa por el Art. 166. -/
example : puedeIngresarALaCarrera .artesCulturaYPatrimonio
    ⟨40, true, false, true, true, false, true, true, false⟩ = false := by decide
example : puedeIngresarALaCarrera .artesCulturaYPatrimonio
    ⟨18, true, true, true, true, false, true, true, false⟩ = true := by decide

/-- Art. 227 (Disposición General Séptima, en la copia después de ese artículo): "Hasta que el Sistema
Nacional de Educación cuente con el número suficiente de docentes en las áreas de formación estética y
artística, podrán ingresar a la carrera educativa pública, en la categoría correspondiente, los bachilleres
que acreditaren experiencia en docencia artística". El nombramiento es provisional y dura
`aniosDelNombramientoArtistico`: por eso no se pide el título superior, el registro de candidatos aptos ni
el concurso, y sí los demás requisitos del Art. 166 (I-2321). -/
def puedeIngresarComoBachillerArtista (faltanDocentesDeArte esBachiller experienciaEnDocenciaArtistica : Bool)
    (a : AspiranteDocente) : Bool :=
  faltanDocentesDeArte && esBachiller && experienciaEnDocenciaArtistica && decide (18 ≤ a.edad) &&
    a.nacionalidadAdmitida && a.superaEvaluacionPsicologica && !a.incursoEnProhibicion

/-- El bachiller sin título superior entra por esta vía si tiene experiencia en docencia artística y
mientras falten docentes de arte. -/
example : puedeIngresarComoBachillerArtista true true true
      ⟨40, true, false, false, false, false, true, true, false⟩ = true ∧
    puedeIngresarComoBachillerArtista true true false
      ⟨40, true, false, false, false, false, true, true, false⟩ = false ∧
    puedeIngresarComoBachillerArtista false true true
      ⟨40, true, false, false, false, false, true, true, false⟩ = false := by decide

/-- Historia de quien quiere ingresar o reingresar. -/
structure Antecedentes where
  inhabilidadParaCargosPublicos : Bool
  condenaPenalEjecutoriada : Bool
  destituidoDeLaCarreraEducativa : Bool
  jubiladoPorEdadYServicio : Bool
  deriving Repr, DecidableEq

/-- Art. 167: "Se prohíbe el ingreso o reingreso a la carrera educativa pública" por inhabilidad para
cargos públicos, por "sentencia condenatoria ejecutoriada en materia penal", por "Haber sido cesado en
sus funciones dentro de la carrera educativa pública por destitución" y por "Haberse jubilado por edad y
años de servicio". Que la condena penal inhabilite se mide según la LOSEP, a la que remite. -/
def prohibidoIngresar (a : Antecedentes) : Bool :=
  a.inhabilidadParaCargosPublicos || a.condenaPenalEjecutoriada ||
    a.destituidoDeLaCarreraEducativa || a.jubiladoPorEdadYServicio

/-- El docente destituido no vuelve a la carrera, aunque no tenga ninguna otra causa. La ley no pone
plazo a esta prohibición. -/
theorem destituido_no_reingresa (a : Antecedentes)
    (h : a.destituidoDeLaCarreraEducativa = true) : prohibidoIngresar a = true := by
  simp [prohibidoIngresar, h]

/-! ## Art. 168: título en otra área -/

/-- Art. 168: los profesionales con títulos que "no correspondan a los de ciencias de la educación"
"deberán aprobar programas de capacitación en pedagogía, didáctica y profesionalización docente",
"caso contrario no podrán ascender de categoría." No impide ingresar, impide ascender. -/
def puedeAscenderPorSuTitulo (tituloEnEducacion aproboCapacitacionPedagogica : Bool) : Bool :=
  tituloEnEducacion || aproboCapacitacionPedagogica

example : puedeAscenderPorSuTitulo false false = false := by decide

/-! ## Arts. 173 a 175: vacantes, banco de elegibles y pruebas -/

/-- Con qué se cubre una vacante. -/
inductive CoberturaDeVacante where
  | provisionalUOcasional
  | nombramientoDefinitivo
  deriving Repr, DecidableEq

/-- Art. 173: el distrito cubre la vacante "inmediatamente y de manera temporal, mediante el otorgamiento
de nombramientos provisionales o la contratación por servicios ocasionales". "En los casos de que la
vacante se produzca por ausencia definitiva", se llena "en base al banco de elegibles" y con "el
correspondiente nombramiento definitivo". Si no hay elegibles, la cobertura es temporal hasta el
concurso. -/
def coberturaDeVacante (ausenciaDefinitiva hayElegibles : Bool) : CoberturaDeVacante :=
  if ausenciaDefinitiva && hayElegibles then .nombramientoDefinitivo else .provisionalUOcasional

/-- Art. 173: "Los concursos deberán llevarse a término en un plazo máximo de sesenta días". Días de
calendario (I-95). -/
def concursoEnPlazo (dias : Nat) : Bool := decide (dias ≤ 60)

/-- Art. 174: quienes están en el banco "solo podrán permanecer en el registro hasta 6 años, y cuando
sean llamadas se verificará que no estén incursos en ningún impedimento de Ley." Días desde el registro,
con años de 365 días (I-02). -/
def puedeSerLlamadoDelBanco (diasEnElRegistro : Nat) (tieneImpedimento : Bool) : Bool :=
  decide (diasEnElRegistro ≤ 6 * 365) && !tieneImpedimento

example : puedeSerLlamadoDelBanco 2190 false = true := by decide
example : puedeSerLlamadoDelBanco 2191 false = false := by decide

/-- Art. 175: "El derecho de apelación caducará en el plazo de 30 días después de notificado los
resultados a los aspirantes." -/
def apelacionDePruebaEnPlazo (dias : Nat) : Bool := decide (dias ≤ 30)

/-! ## Arts. 177 a 180: resultados, recalificación y recursos -/

/-- Art. 178: el nombramiento definitivo se otorga "en el plazo de 30 días posterior a este
proceso". -/
def nombramientoEnPlazo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Lo que se sabe de un finalista. -/
structure Finalista where
  /-- Suma de pruebas, méritos, clase demostrativa y puntajes adicionales. -/
  puntaje : Nat
  sePosesiona : Bool
  deriving Repr, DecidableEq

/-- Art. 178: el nombramiento va "Al candidato que obtenga la mejor calificación en la sumatoria de las
pruebas, méritos, clase demostrativa y puntajes adicionales", y si "no se posesione de conformidad con
la Ley se expedirá el nombramiento al siguiente mejor puntuado." Recibe la lista de mayor a menor
puntaje. -/
def ganadorDelConcurso (ordenados : List Finalista) : Option Finalista :=
  ordenados.find? (·.sePosesiona)

example : ganadorDelConcurso [⟨95, false⟩, ⟨90, true⟩, ⟨88, true⟩] = some ⟨90, true⟩ := by decide

/-- Quien gana tomó posesión. -/
theorem ganador_se_posesiona (l : List Finalista) (f : Finalista)
    (h : ganadorDelConcurso l = some f) : f.sePosesiona = true :=
  List.find?_some (p := fun x : Finalista => x.sePosesiona) h

/-- Art. 179: se pide la recalificación "dentro del término de cinco días contados a partir de la
publicación de los resultados". Días hábiles. -/
def recalificacionPedidaEnTermino (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 5)

/-- Art. 179: la recalificación "será resuelta y notificada en un término de treinta días
improrrogables." Días hábiles. -/
def recalificacionResueltaEnTermino (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 30)

/-- Art. 180: hay recursos "Exclusivamente de las resoluciones de recalificación y declaratoria de
vencedores del concurso", y "se interpondrán en el efecto devolutivo." El recurso no detiene el
nombramiento. -/
def recursoSuspendeElNombramiento (_esDeRecalificacion : Bool) : Bool := false

/-! ## Arts. 182 a 184: cargos directivos -/

/-- Art. 182: los directivos "durarán cinco años en funciones y podrán postular para un nuevo periodo en
la misma institución educativa por una sola vez." Recibe los períodos ya cumplidos en esa
institución. -/
def puedePostularEnLaMismaInstitucion (periodosCumplidos : Nat) : Bool :=
  decide (periodosCumplidos ≤ 1)

/-- Nadie dirige la misma institución más de diez años como titular. -/
theorem directivo_maximo_diez_anios (p : Nat) (h : puedePostularEnLaMismaInstitucion p = true) :
    5 * (p + 1) ≤ 10 := by
  simp only [puedePostularEnLaMismaInstitucion, decide_eq_true_eq] at h; omega

/-- Autoridades de la institución, para el orden de subrogación. -/
inductive AutoridadDelPlantel where
  | rectorODirector
  | vicerrectorOSubdirector
  | primerVocalDelConsejo
  | vocalSuplente
  deriving Repr, DecidableEq

/-- Art. 182: "El Director o Rector por el Subdirector o Vicerrector." "El Subdirector o Vicerrector por
el primer vocal del Consejo Ejecutivo de la institución educativa." "Los Vocales principales del
Consejo Ejecutivo por los suplentes en el orden de su elección." -/
def subrogante : AutoridadDelPlantel → Option AutoridadDelPlantel
  | .rectorODirector => some .vicerrectorOSubdirector
  | .vicerrectorOSubdirector => some .primerVocalDelConsejo
  | .primerVocalDelConsejo => some .vocalSuplente
  | .vocalSuplente => none

/-- Art. 182: "El encargo tendrá una duración máxima de tres meses." -/
def encargoValido (meses : Nat) : Bool := decide (meses ≤ 3)

/-- Art. 183: la vacante directiva se llena por concurso "convocado en los medios de comunicación pública
a nivel nacional en un máximo de tres meses posteriores a la declaratoria de vacante del cargo". -/
def convocatoriaDirectivaEnPlazo (meses : Nat) : Bool := decide (meses ≤ 3)

/-- El encargo dura lo mismo que el tiempo para convocar. Si se convoca al tercer mes, el encargo vence
antes de que el concurso termine, aunque todo se haya hecho dentro de los plazos. -/
theorem encargo_vence_antes_del_concurso (mesesDelConcurso : Nat) (h : 0 < mesesDelConcurso) :
    convocatoriaDirectivaEnPlazo 3 = true ∧ encargoValido (3 + mesesDelConcurso) = false := by
  refine ⟨rfl, ?_⟩
  simp only [encargoValido, decide_eq_false_iff_not]; omega

/-- Art. 183: el docente encargado percibe "la diferencia del valor entre su sueldo y el del cargo
directivo que se le encargue." Si el cargo paga menos, no hay diferencia que pagar. -/
def diferenciaPorEncargo (sueldo sueldoDelCargo : Nat) : Nat := sueldoDelCargo - sueldo

/-- Con la diferencia, el encargado recibe el mayor de los dos sueldos. -/
theorem encargado_recibe_el_mayor (s c : Nat) : s + diferenciaPorEncargo s c = max s c := by
  simp only [diferenciaPorEncargo]; omega

/-- Cargos directivos. -/
inductive CargoDirectivo where
  | rector
  | director
  | vicerrector
  | subdirector
  | inspector
  | subinspector
  deriving Repr, DecidableEq

/-- Experiencia docente de un postulante, en años. -/
structure Experiencia where
  enElSectorPublico : Nat
  conNombramientoDefinitivo : Nat
  deriving Repr, DecidableEq

/-- Art. 184, literal b: "Acreditar por lo menos diez años de docente en el sector público acumulados en
cualquier modalidad contractual". Y: "Los vicerrectores, directores, subdirectores, inspectores,
subinspectores." cumplen los otros literales y acreditan "por lo menos cinco años de docente con
nombramiento definitivo." El director está en la lista de los cinco años (I-2307). -/
def experienciaSuficiente (c : CargoDirectivo) (e : Experiencia) : Bool :=
  match c with
  | .rector => decide (10 ≤ e.enElSectorPublico)
  | _ => decide (5 ≤ e.conNombramientoDefinitivo)

/-- Los requisitos de rector y de vicerrector no están uno dentro del otro: diez años de contratos bastan
para rector y no para vicerrector. -/
theorem rector_sin_nombramiento_definitivo :
    experienciaSuficiente .rector ⟨10, 0⟩ = true ∧
      experienciaSuficiente .vicerrector ⟨10, 0⟩ = false ∧
      experienciaSuficiente .vicerrector ⟨5, 5⟩ = true ∧
      experienciaSuficiente .rector ⟨5, 5⟩ = false := by decide

/-- Los demás requisitos del Art. 184. -/
structure PostulanteADirectivo where
  tituloDeEducacionRegistrado : Bool
  experiencia : Experiencia
  /-- Si a este concurso le corresponden evaluaciones. -/
  correspondeEvaluacion : Bool
  aprueboEvaluaciones : Bool
  dominaIdiomaAncestral : Bool
  sinProhibiciones : Bool
  deriving Repr, DecidableEq

/-- Art. 184: "Tener título profesional de tercer o cuarto nivel en el campo de la educación", la
experiencia, "Aprobar las evaluaciones realizadas por la entidad pública de Evaluación Educativa en los
casos que corresponda", el idioma ancestral "en el caso de instituciones interculturales bilingües" y no
estar en ninguna prohibición. -/
def puedeConcursarParaDirectivo (c : CargoDirectivo) (institucionBilingue : Bool)
    (p : PostulanteADirectivo) : Bool :=
  p.tituloDeEducacionRegistrado && experienciaSuficiente c p.experiencia &&
    (!p.correspondeEvaluacion || p.aprueboEvaluaciones) &&
    (!institucionBilingue || p.dominaIdiomaAncestral) && p.sinProhibiciones

example : puedeConcursarParaDirectivo .rector true ⟨true, ⟨12, 12⟩, true, true, false, true⟩ = false := by
  decide

/-- La evaluación no aprobada impide concursar solo cuando corresponde evaluar. -/
example : puedeConcursarParaDirectivo .rector false ⟨true, ⟨12, 12⟩, true, false, false, true⟩ = false ∧
    puedeConcursarParaDirectivo .rector false ⟨true, ⟨12, 12⟩, false, false, false, true⟩ = true := by
  decide

/-- Art. 184: en los particulares los requisitos del estatuto "deberán ser al menos los exigidos para las
autoridades de los establecimientos educativos públicos." Años de docencia que pide el estatuto para
rector. -/
def estatutoParticularValido (aniosQuePideElEstatuto : Nat) : Bool :=
  experienciaSuficiente .rector ⟨aniosQuePideElEstatuto, 0⟩

example : estatutoParticularValido 9 = false ∧ estatutoParticularValido 10 = true := by decide

end LeyesEcuador.Educacion
