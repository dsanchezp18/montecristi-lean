import LeyesEcuador.Educacion.LoeiConcursos

/-!
# Escalafón docente (LOEI, Arts. 168, 185, 187, 189, 190 y 194 a 199)

Autor: Daniel Sánchez

Las diez categorías del escalafón, el grado de remuneración de cada una y lo que se pide para ascender.
Hay dos rutas: la de quien ingresó en la categoría G y la de quien tiene título técnico o tecnológico.
En casi todas las categorías la segunda pide ocho años más.
-/

namespace LeyesEcuador.Educacion

/-! ## Art. 187: categorías y remuneración -/

/-- Art. 187: "El escalafón docente se divide en diez categorías". -/
inductive Categoria where
  | J | I | H | G | F | E | D | C | B | A
  deriving Repr, DecidableEq

/-- Todas las categorías, de la más baja a la más alta. -/
def categorias : List Categoria := [.J, .I, .H, .G, .F, .E, .D, .C, .B, .A]

/-- Son diez y no falta ninguna. -/
theorem son_diez_categorias : categorias.length = 10 ∧ ∀ c, c ∈ categorias := by
  refine ⟨rfl, ?_⟩
  intro c; cases c <;> decide

/-- Art. 187: grado de Servidor Público que da la remuneración de cada categoría. J, I y H perciben "una
remuneración equivalente a la escala de Servidor Público 1"; G, la de "Servidor Público 3"; y de F a A,
la de los grados 4 a 9 "de la Escala de Remuneraciones Mensuales Unificadas del Sector Público". -/
def gradoDeServidorPublico : Categoria → Nat
  | .J | .I | .H => 1
  | .G => 3
  | .F => 4
  | .E => 5
  | .D => 6
  | .C => 7
  | .B => 8
  | .A => 9

/-- Las tres categorías sin nombramiento definitivo ganan lo mismo, y ninguna categoría tiene el grado
2. -/
theorem sin_grado_dos : gradoDeServidorPublico .J = gradoDeServidorPublico .H ∧
    ∀ c, gradoDeServidorPublico c ≠ 2 := by
  refine ⟨rfl, ?_⟩
  intro c; cases c <;> decide

/-! ## Categoría de ingreso -/

/-- Título del docente. -/
inductive Titulo where
  /-- Tercer nivel (técnico, tecnológico o de grado) en un área distinta de educación. -/
  | otraArea
  | tecnicoEnEducacion
  | licenciadoEnEducacion
  /-- Profesional de otra disciplina con posgrado en docencia. -/
  | otraAreaConPosgradoEnDocencia
  deriving Repr, DecidableEq

/-- Art. 187: categoría de los docentes "que laboren mediante contratos ocasionales o nombramientos
provisionales". J es para títulos "en otras áreas del conocimiento distintas a las de educación"; I,
para "títulos de tercer nivel técnico o tecnológico en educación"; H, para "títulos de tercer nivel de
grado en educación o cuarto nivel en educación". -/
def categoriaSinNombramientoDefinitivo : Titulo → Categoria
  | .otraArea => .J
  | .tecnicoEnEducacion => .I
  | .licenciadoEnEducacion => .H
  | .otraAreaConPosgradoEnDocencia => .H

/-- Art. 187: G "Es la categoría de ingreso a la carrera docente pública en los casos en que el título sea
de licenciado en ciencias de la educación o profesional de otras disciplinas con título de posgrado en
docencia." Para los demás títulos el artículo no dice con qué categoría se ingresa (I-2310). -/
def categoriaDeIngreso : Titulo → Option Categoria
  | .licenciadoEnEducacion | .otraAreaConPosgradoEnDocencia => some .G
  | _ => none

/-- El Art. 166 deja ingresar a la carrera con un título técnico en educación, y el Art. 187 no le asigna
categoría de ingreso. -/
theorem tecnico_sin_categoria_de_ingreso : categoriaDeIngreso .tecnicoEnEducacion = none := rfl

/-! ## Ascenso -/

/-- Art. 187: años de experiencia para el ascenso de quienes "ingresen en la categoría G". F pide "cuatro
años de experiencia"; E, "ocho años de experiencia"; D, "doce años de experiencia"; C, "dieciséis años
de experiencia"; B, "veinte años de experiencia"; y A, "veinticuatro años de experiencia". -/
def aniosDesdeG : Categoria → Option Nat
  | .F => some 4
  | .E => some 8
  | .D => some 12
  | .C => some 16
  | .B => some 20
  | .A => some 24
  | _ => none

/-- Art. 187: años de experiencia para "los docentes con título técnico o tecnológico". F pide "doce años
de experiencia"; E, "dieciséis años de experiencia"; D, "veinte años de experiencia"; B, "veintiocho
años de experiencia"; y A, "treinta y dos años de experiencia". En C la segunda ruta no es para ellos:
es para "los docentes con título de licenciado en ciencias de la educación y veinticuatro años de
experiencia". El modelo sigue el texto (I-2311). -/
def aniosConTituloTecnico : Categoria → Option Nat
  | .F => some 12
  | .E => some 16
  | .D => some 20
  | .B => some 28
  | .A => some 32
  | _ => none

/-- La ruta del título técnico pide siempre ocho años más que la de la categoría G. -/
theorem tecnico_ocho_anios_mas (c : Categoria) (g t : Nat) (hg : aniosDesdeG c = some g)
    (ht : aniosConTituloTecnico c = some t) : t = g + 8 := by
  cases c <;> simp_all [aniosDesdeG, aniosConTituloTecnico] <;> omega

/-- En la categoría C no hay ruta para el título técnico, y sí la hay en B y en A. Los veinticuatro años
que el texto pide ahí al licenciado son justo los que daría la regla de los ocho años más. -/
theorem categoria_C_sin_ruta_tecnica :
    aniosConTituloTecnico .C = none ∧ (aniosConTituloTecnico .B).isSome = true ∧
      (aniosDesdeG .C).map (· + 8) = some 24 := by decide

/-- Lo que se comprueba de un docente que quiere ascender. -/
structure DocenteEnCarrera where
  ingresoEnG : Bool
  tituloTecnico : Bool
  licenciadoEnEducacion : Bool
  anios : Nat
  aproboCursos : Bool
  aproboMentoria : Bool
  aproboEvaluacion : Bool
  tituloDeCuartoNivel : Bool
  maestriaEnElAmbitoEducativo : Bool
  enComisionDeServicios : Bool
  /-- Su título profesional es en ciencias de la educación. -/
  tituloEnEducacion : Bool
  /-- Capacitación en pedagogía, didáctica y profesionalización docente (Art. 168). -/
  aproboCapacitacionPedagogica : Bool
  deriving Repr, DecidableEq

/-- Los años alcanzan para una ruta. -/
def alcanza (requeridos : Option Nat) (anios : Nat) : Bool :=
  match requeridos with
  | none => false
  | some n => decide (n ≤ anios)

/-- Art. 187: en D, C, B y A, quienes ingresaron en G pueden aprobar "los cursos de formación requeridos o
que hayan aprobado el programa de mentoría y el proceso de evaluación correspondiente". La mentoría
reemplaza a los cursos y no a la evaluación (I-2312). -/
def mentoriaReemplazaCursosDesdeG : Categoria → Bool
  | .D | .C | .B | .A => true
  | _ => false

/-- Primera ruta del Art. 187: "docentes con cuatro años de experiencia que ingresen en la categoría G de
la carrera docente pública y aprueben los cursos de formación requeridos y el proceso de evaluación
correspondiente", y sus iguales en las otras categorías. -/
def rutaDesdeG (c : Categoria) (d : DocenteEnCarrera) : Bool :=
  d.ingresoEnG && alcanza (aniosDesdeG c) d.anios &&
    (d.aproboCursos || (mentoriaReemplazaCursosDesdeG c && d.aproboMentoria)) && d.aproboEvaluacion

/-- Segunda ruta del Art. 187. Para el título técnico, la mentoría solo reemplaza a los cursos en la
categoría B. En C es la ruta del licenciado con veinticuatro años. -/
def segundaRuta (c : Categoria) (d : DocenteEnCarrera) : Bool :=
  let formacion := d.aproboCursos || (c == .B && d.aproboMentoria)
  let titulo := d.tituloTecnico && alcanza (aniosConTituloTecnico c) d.anios
  let licenciado := c == .C && d.licenciadoEnEducacion && decide (24 ≤ d.anios)
  (titulo || licenciado) && formacion && d.aproboEvaluacion

/-- Art. 187: "Es requisito para ascender a la categoría D tener un título de cuarto nivel." En B y en A
"tener un título de maestría en el ámbito educativo". En C el texto no pide ninguno. -/
def tituloParaAscender (c : Categoria) (d : DocenteEnCarrera) : Bool :=
  match c with
  | .D => d.tituloDeCuartoNivel
  | .B | .A => d.maestriaEnElAmbitoEducativo
  | _ => true

/-- Art. 187: requisitos para ascender a una categoría de F a A. "Los docentes que se encuentren en
comisión de servicios no podrán participar del proceso de promoción hasta que finalicen dicha
comisión." Art. 168: quien tiene un título ajeno a la educación necesita además la capacitación en
pedagogía, "caso contrario no podrán ascender de categoría." -/
def cumpleParaAscender (c : Categoria) (d : DocenteEnCarrera) : Bool :=
  !d.enComisionDeServicios && tituloParaAscender c d &&
    puedeAscenderPorSuTitulo (d.tituloEnEducacion || d.licenciadoEnEducacion)
      d.aproboCapacitacionPedagogica &&
    (rutaDesdeG c d || segundaRuta c d)

/-- Un docente que ingresó en G con doce años, cursos, evaluación y cuarto nivel cumple para D. -/
example : cumpleParaAscender .D
    ⟨true, false, true, 12, true, false, true, true, true, false, true, false⟩ = true := by decide
/-- El mismo docente sin título de cuarto nivel no cumple para D. -/
example : cumpleParaAscender .D
    ⟨true, false, true, 12, true, false, true, false, false, false, true, false⟩ = false := by decide

/-- Un docente con título técnico ajeno a la educación asciende a F solo con la capacitación en
pedagogía. -/
example : cumpleParaAscender .F
      ⟨false, true, false, 12, true, false, true, false, false, false, false, false⟩ = false ∧
    cumpleParaAscender .F
      ⟨false, true, false, 12, true, false, true, false, false, false, false, true⟩ = true := by decide

/-- Sin evaluación no hay ascenso por ninguna ruta, aunque se haya aprobado la mentoría. -/
theorem sin_evaluacion_no_asciende (c : Categoria) (d : DocenteEnCarrera)
    (h : d.aproboEvaluacion = false) : cumpleParaAscender c d = false := by
  simp [cumpleParaAscender, rutaDesdeG, segundaRuta, h]

/-- Un docente con título técnico, que no ingresó en G ni es licenciado, no cumple para C con ningún
número de años. -/
theorem tecnico_no_llega_a_C (d : DocenteEnCarrera) (hg : d.ingresoEnG = false)
    (hl : d.licenciadoEnEducacion = false) : cumpleParaAscender .C d = false := by
  simp [cumpleParaAscender, rutaDesdeG, segundaRuta, aniosConTituloTecnico, alcanza, hg, hl]

/-- Mientras dura la comisión de servicios no se asciende. El Art. 182 declara en comisión a los rectores
y directores, y su tiempo cuenta para el ascenso posterior. -/
theorem en_comision_no_asciende (c : Categoria) (d : DocenteEnCarrera)
    (h : d.enComisionDeServicios = true) : cumpleParaAscender c d = false := by
  simp [cumpleParaAscender, h]

/-- Art. 187: G es "también categoría de ascenso para los docentes de categoría H con ocho años de
experiencia en el magisterio, que aprueben los cursos de formación requeridos y el proceso de
evaluación correspondiente." También es un ascenso de categoría, así que rige la condición del Art. 168
para el profesional de otra disciplina con posgrado en docencia. -/
def asciendeDeHaG (anios : Nat)
    (aproboCursos aproboEvaluacion tituloEnEducacion aproboCapacitacionPedagogica : Bool) : Bool :=
  decide (8 ≤ anios) && aproboCursos && aproboEvaluacion &&
    puedeAscenderPorSuTitulo tituloEnEducacion aproboCapacitacionPedagogica

example : asciendeDeHaG 7 true true true false = false ∧ asciendeDeHaG 8 true true true false = true ∧
    asciendeDeHaG 8 true true false false = false := by decide

/-- Categoría inmediata superior. -/
def inmediataSuperior : Categoria → Option Categoria
  | .J => some .I
  | .I => some .H
  | .H => some .G
  | .G => some .F
  | .F => some .E
  | .E => some .D
  | .D => some .C
  | .C => some .B
  | .B => some .A
  | .A => none

/-- Art. 227 (Disposición General Trigésima Cuarta, que en la copia sigue a ese artículo): hay ascenso
cuando el docente "pasa de la escala en que se encuentra ubicado a la inmediata superior", y
recategorización en "el proceso de cambio de categoría de forma acelerada que se tramita por una sola
vez en la carrera." Acelerar la carrera es subir: la recategorización lleva a una categoría más alta. -/
def cambioDeCategoriaValido (desde hasta : Categoria) (recategorizacion yaSeRecategorizo : Bool) : Bool :=
  if recategorizacion then
    !yaSeRecategorizo && decide (categorias.idxOf desde < categorias.idxOf hasta)
  else inmediataSuperior desde == some hasta

example : cambioDeCategoriaValido .G .E false false = false := by decide
example : cambioDeCategoriaValido .G .E true false = true := by decide
/-- Bajar o quedarse en la misma categoría no es recategorizarse. -/
example : cambioDeCategoriaValido .A .J true false = false ∧
    cambioDeCategoriaValido .G .G true false = false := by decide

/-- Un docente con título técnico que está en D no puede pasar a B por ascenso, porque C queda en medio y
no tiene ruta para él. Le queda la recategorización. -/
theorem de_D_a_B_solo_recategorizando :
    cambioDeCategoriaValido .D .B false false = false ∧
      cambioDeCategoriaValido .D .B true false = true := by decide

/-! ## Arts. 189 y 194 a 199: funciones y promoción -/

/-- Funciones a las que un docente puede ser promovido. -/
inductive Funcion where
  | mentor
  | inspectorOSubinspector
  | vicerrectorOSubdirector
  | auditor
  | asesor
  deriving Repr, DecidableEq

/-- Nivel mínimo del título para la promoción. Arts. 195, 198 y 199: "título de cuarto nivel". Art. 196:
"Acreditar título de tercer nivel y especialización en áreas relacionadas a gestión o administración
educativa o afines". Art. 197: "título de tercer o cuarto nivel en áreas de la educación". -/
def nivelMinimoDelTitulo : Funcion → Nat
  | .mentor | .auditor | .asesor => 4
  | .inspectorOSubinspector | .vicerrectorOSubdirector => 3

/-- Arts. 198 y 199: para auditor y asesor hay que "Haber ejercido un cargo o función directiva en el
Sistema Educativo o haber desempeñado la función de docente-mentor" por "al menos un año". El año se
exige de las dos experiencias (I-2313). Meses de experiencia mínima. -/
def mesesDeExperienciaDirectivaOMentor : Funcion → Nat
  | .auditor | .asesor => 12
  | _ => 0

/-- Lo que se comprueba de quien busca una promoción. -/
structure CandidatoAPromocion where
  superaEvaluaciones : Bool
  nivelDelTitulo : Nat
  /-- El título es de una de las áreas que pide el artículo de esa función. -/
  tituloEnElAreaExigida : Bool
  apruebaExamenes : Bool
  /-- Programa de formación de mentoría o de directivos, si la función lo pide. -/
  apruebaFormacion : Bool
  mesesDirectivoOMentor : Nat
  categoriaMinima : Bool
  dominaLenguaAncestral : Bool
  ganaConcurso : Bool
  deriving Repr, DecidableEq

/-- Funciones que piden un programa de formación (Arts. 195, 196 y 197). -/
def pideFormacion : Funcion → Bool
  | .mentor | .inspectorOSubinspector | .vicerrectorOSubdirector => true
  | _ => false

/-- Art. 194: a la promoción se accede "únicamente mediante concurso público de méritos y oposición." Arts.
195 a 197: antes hay que "Superar las evaluaciones tomadas por el Instituto Nacional de Evaluación
Educativa", tener el título, aprobar los exámenes de selección y el programa de formación en su caso.
Arts. 196 a 199: y "Acreditar su pertenencia en la categoría mínima del escalafón", que el Art. 195 no
pide al mentor. En la educación bilingüe se suma la "solvencia en el manejo de la lengua ancestral". Los
Arts. 195 a 199 fijan también el área del título: gestión o administración educativa para el inspector, y
educación o afines para los demás, con las ciencias sociales para el asesor. -/
def puedePromoverse (f : Funcion) (bilingue : Bool) (c : CandidatoAPromocion) : Bool :=
  c.superaEvaluaciones && decide (nivelMinimoDelTitulo f ≤ c.nivelDelTitulo) &&
    c.tituloEnElAreaExigida && c.apruebaExamenes &&
    (!pideFormacion f || c.apruebaFormacion) &&
    decide (mesesDeExperienciaDirectivaOMentor f ≤ c.mesesDirectivoOMentor) &&
    (f == .mentor || c.categoriaMinima) && (!bilingue || c.dominaLenguaAncestral) && c.ganaConcurso

example : puedePromoverse .asesor false ⟨true, 4, true, true, false, 11, true, false, true⟩ = false := by
  decide
example : puedePromoverse .asesor false ⟨true, 4, true, true, false, 12, true, false, true⟩ = true := by
  decide

/-- Un cuarto nivel en un área ajena no sirve para ser mentor. -/
example : puedePromoverse .mentor false ⟨true, 4, false, true, true, 0, false, false, true⟩ = false := by
  decide

end LeyesEcuador.Educacion
