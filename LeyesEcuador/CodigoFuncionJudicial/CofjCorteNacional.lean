import LeyesEcuador.CodigoFuncionJudicial.CofjCompetencia

/-!
# Corte Nacional de Justicia (Código Orgánico de la Función Judicial, Arts. 173, 173.1, 173.2, 175, 177, 179, 180, 181, 182, 183, 185, 186, 189, 190, 191, 192, 194, 195, 198, 199, 200, 201, 202, 203 y 204)

Autor: Daniel Sánchez

Integración, renovación, votaciones y fueros de la Corte Nacional. El período, el número de jueces y los
requisitos ya están en `LeyesEcuador/Constitucion/FuncionJudicial.lean`; aquí se enlazan y se agrega lo
que solo dice el Código: cuántos votos hacen falta, qué pasa si nadie los reúne, quién reemplaza a un juez
que sale antes y cuándo un precedente se vuelve obligatorio por silencio.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Arts. 173 y 173.1: integración y renovación -/

/-- Art. 173: la Corte tiene "veintiún juezas y jueces", nombrados "para un período de nueve años", y se renueva "por
tercios cada tres años." Cuántos cambian en cada renovación y cuántas renovaciones completan la Corte. -/
def renovacion (jueces periodo cadaCuantosAnios : Nat) : Nat × Nat :=
  let tandas := periodo / cadaCuantosAnios
  (jueces / tandas, tandas)

/-- Siete jueces cada tres años, en tres tandas, con los números de la Constitución. -/
theorem renovacion_como_constitucion :
    renovacion Constitucion.juecesCorteNacional Constitucion.aniosCorteNacional 3 = (7, 3) ∧
      (renovacion Constitucion.juecesCorteNacional Constitucion.aniosCorteNacional 3).1 =
        Constitucion.juecesCorteNacional / 3 := by decide

/-- Art. 173.1, numeral 1: "Las y los jueces que hayan cumplido nueve años cesarán en su cargo de forma
inmediata." Es una de las excepciones que anuncia el Art. 133: el juez nacional no se prorroga (I-2526). -/
def juezNacionalSigue (aniosCumplidos : Nat) (_yaHayReemplazo : Bool) : Bool := decide (aniosCumplidos < 9)

/-- Al juez de carrera cuyo cargo terminó lo prorroga el Art. 133 hasta que llegue el reemplazo; al nacional no. -/
theorem el_juez_nacional_no_se_prorroga :
    juezNacionalSigue 9 false = false ∧ juezSigueEnElCargo .finDelPeriodo false = true := by decide

/-- Art. 173.1, numeral 2: al juez que cesa antes lo reemplaza el conjuez "mejor puntuado en la última evaluación",
"hasta terminar el período correspondiente al de la jueza o juez cesado"; si no acepta, "se nombrará al
siguiente mejor puntuado." La lista viene de mejor a peor, con quien acepta. -/
def reemplazoDelCesado (conjueces : List (Nat × Bool)) : Option Nat := ocupaElCargo conjueces

/-- Años que servirá el reemplazo. -/
def aniosDelReemplazo (aniosServidosPorElCesado : Nat) : Nat := 9 - aniosServidosPorElCesado

/-- Art. 173.1: el conjuez que reemplazó puede concursar después "siempre que el reemplazo en virtud de la cesación
del titular no supere dos tercios del período de nueve años." Es decir, seis años. -/
def conjuezPuedeConcursar (aniosDeReemplazo : Nat) : Bool := decide (3 * aniosDeReemplazo ≤ 2 * 9)

/-- Entrar a reemplazar cuando el titular llevaba menos de tres años cierra la puerta al concurso siguiente. -/
theorem reemplazo_largo_impide_concursar (s : Nat) :
    conjuezPuedeConcursar (aniosDelReemplazo s) = true ↔ 3 ≤ s := by
  unfold conjuezPuedeConcursar aniosDelReemplazo
  rw [decide_eq_true_iff]
  omega

/-! ## Arts. 173.2 y 175: salir y entrar -/

/-- Art. 173.2: el Consejo de la Judicatura, "a través de un procedimiento administrativo con veeduría ciudadana",
puede cesar a un juez nacional por "Incapacidad física o mental permanente, debidamente comprobada y
declarada por un tribunal de médicos", por una infracción del Art. 109 o por otra causa legal expresa. Una
falta leve o grave no basta. -/
def juezNacionalCesable (incapacidadDeclarada : Bool) (falta : Option Falta) (otraCausaLegal : Bool) : Bool :=
  incapacidadDeclarada || falta == some .gravisima || otraCausaLegal

theorem falta_grave_no_cesa : juezNacionalCesable false (some .grave) false = false := by decide

/-- Art. 175: ser ecuatoriano en goce de derechos, "Tener título de abogado legalmente reconocido en el país", y haber
ejercido la abogacía, la judicatura o la docencia "por un lapso mínimo de diez años." -/
def cumpleArt175 (a : Constitucion.Abogado) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho && a.probidadNotoria &&
    decide (10 ≤ a.aniosEjercicio)

/-- El Código no agrega nada al Art. 183 de la Constitución. -/
theorem art175_como_art183 (a : Constitucion.Abogado) : cumpleArt175 a = Constitucion.cumpleArt183 a := rfl

/-- Art. 177, numeral 2: el informe del comité de expertos "no tendrá carácter vinculante", y numeral 4: "En ningún caso
la candidata o candidato y la o el impugnante podrán comparecer a un mismo tiempo." Audiencias que hay: una
si nadie impugna, dos si hay impugnación. -/
def audienciasPublicas (hayImpugnacion : Bool) : Nat := if hayImpugnacion then 2 else 1

/-! ## Arts. 179 a 182: el Pleno -/

/-- Resultado de votar una propuesta en el Pleno. -/
inductive Votacion where
  | aprobada
  | pasaALaSiguienteSesion
  | denegada
  | sinQuorum
  deriving Repr, DecidableEq

/-- Art. 179: el quórum "será de por lo menos doce juezas y jueces" y decidir exige "por lo menos doce votos
conformes. De no alcanzarse esta votación, se tomará una nueva en la siguiente sesión; y si en esta segunda
oportunidad tampoco se alcanzan por lo menos los doce votos, la propuesta se considerará denegada." -/
def votaElPleno (presentes aFavor : Nat) (esSegundaVotacion : Bool) : Votacion :=
  if presentes < 12 then .sinQuorum
  else if 12 ≤ aFavor then .aprobada
  else if esSegundaVotacion then .denegada
  else .pasaALaSiguienteSesion

/-- Con el quórum mínimo, solo la unanimidad aprueba: once de doce no alcanza. -/
theorem quorum_minimo_exige_unanimidad (s : Bool) (f : Nat) (hf : f ≤ 12) :
    votaElPleno 12 f s = .aprobada ↔ f = 12 := by
  cases s <;> simp only [votaElPleno] <;> split <;> (try split) <;> simp_all <;> omega

/-- Doce de veintiuno es un voto más que la mayoría absoluta, que se logra con once. Aquí el artículo da el número y
no hace falta leer una fracción (I-2507). -/
theorem doce_pide_un_voto_mas_que_la_mayoria :
    Constitucion.mayoriaAbsoluta 11 Constitucion.juecesCorteNacional = true ∧
      Constitucion.mayoriaAbsoluta 10 Constitucion.juecesCorteNacional = false ∧ 11 + 1 = 12 := by
  decide

/-- Art. 181: los jueces de la Corte Constitucional son juzgados penalmente por el Pleno "con el voto de las dos
terceras partes de sus integrantes". -/
def condenaAJuezConstitucional (votos : Nat) : Bool :=
  Constitucion.alMenos 2 3 votos Constitucion.juecesCorteNacional

/-- Hacen falta catorce votos, dos más que para cualquier otra decisión del Pleno. -/
theorem catorce_votos (v : Nat) : condenaAJuezConstitucional v = true ↔ 14 ≤ v := by
  unfold condenaAJuezConstitucional Constitucion.alMenos Constitucion.juecesCorteNacional
  rw [decide_eq_true_iff]
  omega

/-- Qué hace el Pleno con un criterio que una sala repitió. -/
inductive Pronunciamiento where
  | ratifica
  | seAparta
  | calla
  deriving Repr, DecidableEq

/-- Art. 182: si una sala reitera "por tres ocasiones la misma opinión sobre un mismo punto de derecho", el Pleno decide
"en el plazo de sesenta días". "Si en dicho plazo no se pronuncia, o si ratifica el criterio, esta opinión
constituirá jurisprudencia obligatoria." `dia` es el día en que el Pleno se pronuncia. -/
def esPrecedenteObligatorio (fallosIguales : Nat) (p : Pronunciamiento) (dia : Nat) : Bool :=
  Constitucion.remitePleno fallosIguales &&
    Constitucion.jurisprudenciaObligatoria (p != .calla && decide (dia ≤ 60)) (p == .ratifica)

/-- Apartarse el día 61 ya no sirve: el criterio quedó obligatorio por silencio. -/
theorem apartarse_tarde_no_sirve :
    esPrecedenteObligatorio 3 .seAparta 60 = false ∧ esPrecedenteObligatorio 3 .seAparta 61 = true ∧
      esPrecedenteObligatorio 3 .calla 0 = true ∧ esPrecedenteObligatorio 2 .ratifica 10 = false := by decide

/-! ## Arts. 180 y 199: licencias de los jueces nacionales -/

/-- Quién concede la licencia. -/
inductive ConcedeLicencia where
  | presidente
  | pleno
  deriving Repr, DecidableEq

/-- Art. 199, numeral 5: el Presidente concede "licencia hasta por ocho días a los jueces y demás servidores de la Corte
Nacional de Justicia". Art. 180, numeral 5: el Pleno concede "licencia entre nueve y sesenta días a los jueces
que la integran". De más de sesenta días, ninguno de los dos. -/
def concedeLicencia (dias : Nat) : Option ConcedeLicencia :=
  if dias ≤ 8 then some .presidente else if dias ≤ 60 then some .pleno else none

example : concedeLicencia 8 = some .presidente ∧ concedeLicencia 9 = some .pleno ∧
    concedeLicencia 60 = some .pleno ∧ concedeLicencia 61 = none := by decide

/-! ## Arts. 183 a 191: las salas -/

/-- Art. 183: las seis salas especializadas. -/
inductive Sala where
  | administrativo
  | tributario
  | penal
  | civil
  | laboral
  | familia
  deriving Repr, DecidableEq

def salas : List Sala := [.administrativo, .tributario, .penal, .civil, .laboral, .familia]

/-- Art. 183: el Pleno integra las salas "sin que en ningún caso, el número de jueces por Sala sea inferior a tres." -/
def integracionValida (juecesDeCadaSala : Sala → Nat) : Bool := salas.all (3 ≤ juecesDeCadaSala ·)

/-- Seis salas de tres suman dieciocho: con veintiún jueces quedan tres para reforzar las salas con más causas, sin que
nadie integre dos. -/
theorem holgura_de_tres (n : Sala → Nat) (h : integracionValida n = true)
    (hs : (salas.map n).sum = Constitucion.juecesCorteNacional) (s : Sala) : n s ≤ 6 := by
  simp only [integracionValida, salas, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Constitucion.juecesCorteNacional] at h hs
  cases s <;> omega

/-- Materia del recurso de casación. -/
inductive MateriaDeCasacion where
  | contratosDelEstado
  | propiedadIntelectual
  | coactivaNoTributaria
  | tributariaOAduanera
  | penalOTransito
  | civilMercantil
  | inquilinatoOColusion
  | contratoIndividualDeTrabajo
  | familiaOSucesiones
  | adolescentesInfractores
  deriving Repr, DecidableEq

/-- Art. 185: lo contencioso administrativo conoce las "controversias originadas en contratos celebrados entre el Estado
o las instituciones del sector público y los particulares", los "procesos de propiedad intelectual" y las
"excepciones a la coactiva en materia no tributaria"; lo tributario, "las causas en materia tributaria incluso
la aduanera". Art. 186: lo penal, "Los recursos de casación y revisión en materia penal" y las "infracciones en
materia de tránsito". Art. 189: familia, también "adopción y sucesiones" y los "procesos seguidos contra
adolescentes infractores". Art. 190: lo civil, incluidos "los recursos de casación en materia de inquilinato y
de colusión". Art. 191: lo laboral, los juicios "por relaciones laborales nacidas del contrato individual de
trabajo". -/
def salaCompetente : MateriaDeCasacion → Sala
  | .contratosDelEstado | .propiedadIntelectual | .coactivaNoTributaria => .administrativo
  | .tributariaOAduanera => .tributario
  | .penalOTransito => .penal
  | .civilMercantil | .inquilinatoOColusion => .civil
  | .contratoIndividualDeTrabajo => .laboral
  | .familiaOSucesiones | .adolescentesInfractores => .familia

/-- Una herencia va a la sala de familia y no a la civil; un adolescente infractor tampoco va a la penal. -/
example : salaCompetente .familiaOSucesiones = .familia ∧ salaCompetente .adolescentesInfractores ≠ .penal := by
  decide

/-! ## Arts. 192 a 195: fueros -/

/-- Art. 192: la Sala Penal juzga por delitos de acción pública, entre otros, al Presidente y Vicepresidente, a "los
Asambleístas y las Asambleístas", a los jueces nacionales, a "los jueces de las Cortes Provinciales" y a "los
suplentes de estas autoridades, cuando estuvieren subrogándolos." Pero "En los casos de violencia
intrafamiliar no se reconoce fuero especial". -/
def fueroDeCorteNacional (enLaLista subrogaAUnoDeLaLista violenciaIntrafamiliar : Bool) : Bool :=
  (enLaLista || subrogaAUnoDeLaLista) && !violenciaIntrafamiliar

/-- Ni el Presidente de la República tiene fuero en un caso de violencia intrafamiliar. -/
theorem violencia_intrafamiliar_sin_fuero (l s : Bool) : fueroDeCorteNacional l s true = false := by
  cases l <;> cases s <;> rfl

/-- Art. 194: en acción privada conoce la primera instancia "una jueza o juez de la Sala Penal", la apelación "tres
juezas o jueces" y la casación "otras tres juezas o jueces de la Sala Penal". Jueces distintos que hacen falta
(I-2527). -/
def juecesParaTresInstancias : Nat := 1 + 3 + 3

/-- Art. 195: en las causas civiles, mercantiles, de familia o de trabajo contra diplomáticos, o de un particular contra "la Jefa o del Jefe de
Estado", la primera instancia la resuelve "el Presidente de la Sala"; la apelación, de "tres juezas o jueces, constituidos en Tribunal, designados por
sorteo"; y la casación, de "otras tres juezas o jueces, constituidos en Tribunal". Son las mismas siete personas que en lo penal. -/
def juecesPorInstanciaCivilConFuero : List Nat := [1, 3, 3]

theorem fuero_civil_como_penal : juecesPorInstanciaCivilConFuero.sum = juecesParaTresInstancias := by decide

/-- Conjueces que hay que sortear para completar una causa de fuero, según los titulares de la sala. -/
def conjuecesNecesarios (titulares : Nat) : Nat := juecesParaTresInstancias - titulares

/-- Si cada juez integra una sola sala, la Sala Penal llega a lo sumo a seis jueces y no completa sola las tres
instancias. El Art. 183 permite que el Pleno asigne un juez a más de una sala; ese caso queda fuera. -/
theorem la_sala_penal_no_alcanza (n : Sala → Nat) (h : integracionValida n = true)
    (hs : (salas.map n).sum = Constitucion.juecesCorteNacional) : 1 ≤ conjuecesNecesarios (n .penal) := by
  have := holgura_de_tres n h hs .penal
  simp only [conjuecesNecesarios, juecesParaTresInstancias]
  omega

/-! ## Arts. 198 a 204: presidencia, conjueces y resoluciones -/

/-- Art. 198: la presidencia "durará en sus funciones tres años". "Si la ausencia es definitiva se convocará de
inmediato al Pleno para elegir nueva Presidenta o al Presidente, quien únicamente completará el período."
Art. 183: la presidencia de una sala dura "el período de un año, quien no podrá ser reelecto
inmediatamente." -/
def aniosDePresidencia (esReemplazo : Bool) (aniosYaCorridos : Nat) : Nat :=
  if esReemplazo then 3 - aniosYaCorridos else 3

theorem presidencia_como_constitucion : aniosDePresidencia false 0 = Constitucion.aniosPresidenciaCorteNacional :=
  rfl

/-- Art. 202: cada sala especializada elige su presidencia "En la segunda quincena de cada año". Se lee como del 16 al 31
de enero (I-2543). -/
def eleccionDePresidenciaDeSalaATiempo (mes dia : Nat) : Bool := mes == 1 && decide (16 ≤ dia ∧ dia ≤ 31)

example : eleccionDePresidenciaDeSalaATiempo 1 16 = true ∧ eleccionDePresidenciaDeSalaATiempo 1 15 = false ∧
    eleccionDePresidenciaDeSalaATiempo 2 1 = false := by decide

/-- Art. 200: los conjueces salen de quienes concursaron para la Corte Nacional y "no fueron titularizados de acuerdo con
la nota obtenida"; si no alcanzan, se designa a jueces "a partir del nivel octavo de la carrera judicial." El
nivel se lee como la categoría del Art. 45 (I-2528). -/
def puedeSerConjuez (concursoSinTitularizarse bancoInsuficiente : Bool) (categoria : Nat) : Bool :=
  concursoSinTitularizarse || (bancoInsuficiente && categoriaValida categoria && decide (8 ≤ categoria))

/-- Llegar al nivel octavo toma al menos veintiún años de carrera, más del doble de los diez que pide el Art. 175 para
ser titular. -/
theorem conjuez_de_carrera_tarda_mas_que_el_titular : aniosMinimosHasta 8 = 21 := rfl

/-- Art. 203: "Para que haya resolución de las salas se necesita mayoría absoluta de votos." Si no se obtiene, se llama a
los conjueces, y si tampoco, el Presidente tendrá "voto dirimente". -/
def salaResuelve (votosIguales integrantes : Nat) : Bool :=
  Constitucion.mayoriaAbsoluta votosIguales integrantes

/-- En una sala de tres, dos votos resuelven. -/
example : salaResuelve 2 3 = true ∧ salaResuelve 1 3 = false := by decide

/-- Art. 204: el fallo de mayoría y el voto salvado los firman todos, "bajo pena de destitución si de hecho se resistiere
alguno a firmar", y aun así "la resolución seguirá su curso legal." Discrepar está permitido; no firmar, no. -/
def consecuenciaDeNoFirmar (seResiste : Bool) : Option Sancion := if seResiste then some .destitucion else none

/-- La resolución vale aunque falte una firma. -/
def resolucionSigueSuCurso (_faltaUnaFirma : Bool) : Bool := true

end LeyesEcuador.CodigoFuncionJudicial
