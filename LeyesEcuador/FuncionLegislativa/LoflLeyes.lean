import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.Constitucion.Legislacion
import LeyesEcuador.Constitucion.Participacion
import LeyesEcuador.COGEP.Terminos

/-!
# Trámite ordinario de una ley (Ley Orgánica de la Función Legislativa, Arts. 30, 31, 31.1, 52 a 56, 58, 58.1, 58.2, 60 y 61)

Autor: Daniel Sánchez

Con cuántos votos se aprueba una ley, quién puede proponerla, qué debe cumplir el
proyecto para que el Consejo de Administración Legislativa (CAL) lo califique, y
cuánto puede durar cada paso hasta la votación. El trámite urgente, la sanción y
la objeción están en `LoflUrgenciaYObjecion.lean`.

Los plazos se cuentan en días de calendario y llegan ya contados. Cuando la ley
dice "término" se cuentan días hábiles, como manda la Disposición General Segunda
de la ley reformatoria de 2020.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 52 y 53: qué requiere ley y con cuántos votos -/

/-- Art. 52: "Las atribuciones de la Asamblea Nacional que no requieran de la expedición de una ley
se ejercerán a través de acuerdos o resoluciones." Los seis casos que requieren ley son los del Art.
132 de la Constitución (`requiereLey`). La mayoría depende de la forma del acto: absoluta para la
ley y simple para el acuerdo o la resolución (Art. 8). -/
def apruebaActo (a : ActoDeLaAsamblea) (votos presentes miembros : Nat) : Bool :=
  match formaDelActo a with
  | .ley => absolutaLofl votos miembros
  | .acuerdoOResolucion => mayoriaSimple votos presentes

/-- Cambiar los límites de una parroquia no requiere ley y puede decidirse con 40 votos; cambiar los
de un cantón pide 77. -/
example : apruebaActo (.modificarDivisionTerritorial true) 40 77 151 = true ∧
    apruebaActo (.modificarDivisionTerritorial false) 76 151 151 = false := by decide

/-- Art. 53: las leyes orgánicas "requerirán el voto favorable de la mayoría absoluta de las y los
miembros de la Asamblea Nacional", y "Las leyes ordinarias se aprobarán con el voto favorable de la
mayoría absoluta de las y los miembros de la Asamblea Nacional." La materia no cambia la mayoría. -/
def apruebaLey (_materia : MateriaLey) (votos miembros : Nat) : Bool := absolutaLofl votos miembros

/-- La ley cierra el vacío de la Constitución, que no fija la mayoría de las leyes ordinarias
(I-26): orgánicas y ordinarias se aprueban con los mismos votos. -/
theorem ordinaria_igual_que_organica (m m' : MateriaLey) (v n : Nat) :
    apruebaLey m v n = apruebaLey m' v n := rfl

/-- Los votos que pide esta ley son los que el Art. 133 de la Constitución pide a una ley
orgánica. -/
theorem aprobar_ley_como_art133 (m : MateriaLey) (v n : Nat) :
    apruebaLey m v n = aprobaLeyOrganica v n :=
  absolutaLofl_es_la_de_la_constitucion v n

/-- Con 151 integrantes, 76 votos son más de la mitad y no aprueban una ley: faltan 77 (I-2601). -/
theorem setenta_y_seis_no_bastan :
    mayoriaAbsoluta 76 151 = true ∧ apruebaLey .partidosYElectoral 76 151 = false ∧
      apruebaLey .partidosYElectoral 77 151 = true := by decide

/-! ## Art. 54: iniciativa -/

/-- Quién presenta un proyecto. -/
inductive Proponente where
  | asambleistas (tieneBancada : Bool) (apoyos miembros : Nat)
  | presidenciaDeLaRepublica
  | otraFuncion (enSuCompetencia : Bool)
  /-- Corte Constitucional, Procuraduría, Fiscalía, Defensoría del Pueblo y Defensoría Pública. -/
  | organoDelNumeral4 (enSuMateria : Bool)
  | ciudadania (enGoceDeDerechosPoliticos : Bool) (respaldos padron : Nat)
  deriving Repr

/-- Art. 54: los asambleístas, "con el apoyo de una bancada legislativa o de al menos el cinco por
ciento de sus miembros"; las otras funciones, "en los ámbitos de su competencia"; los órganos del
numeral 4, "en las materias que les corresponda de acuerdo con sus atribuciones"; y la ciudadanía,
con "el respaldo de por lo menos el cero punto veinticinco por ciento de las ciudadanas y ciudadanos
inscritos en el padrón electoral nacional". -/
def puedeProponer : Proponente → Bool
  | .asambleistas b a n => iniciativaAsambleista b a n
  | .presidenciaDeLaRepublica => true
  | .otraFuncion c => c
  | .organoDelNumeral4 m => m
  | .ciudadania g r p => g && iniciativaCiudadana r p

/-- El cero punto veinticinco por ciento es el mismo respaldo que el Art. 103 de la Constitución
pide a la iniciativa popular normativa. -/
theorem respaldo_ciudadano_como_art103 (r p : Nat) :
    puedeProponer (.ciudadania true r p) = alcanza .iniciativaNormativa r p := by
  simp only [puedeProponer, iniciativaCiudadana, alMenos, alcanza, respaldoMinimo, Bool.true_and]
  exact decide_eq_decide.mpr (by omega)

/-! ## Arts. 30 y 55: informe de la Unidad de Técnica Legislativa -/

/-- Art. 30: los informes técnico-jurídicos se remiten "en el plazo máximo de cinco días desde la
fecha de solicitud de su elaboración". -/
def informeTecnicoEnPlazo (solicitud entrega : Nat) : Bool := COGEP.enPlazo 5 solicitud entrega

/-- Art. 55: la Unidad, "después de haber recibido la comunicación de Secretaría General, elaborará
el informe técnico-jurídico no vinculante por proyecto de ley, en el término máximo de cinco días".
-/
def informeTecnicoEnTermino (cal : COGEP.Calendario) (comunicacion entrega : Nat) : Bool :=
  COGEP.enTermino cal 5 comunicacion entrega

/-- Los dos artículos regulan el mismo informe, uno con un plazo y otro con un término. Quien cumple
el plazo del Art. 30 cumple también el término del Art. 55. -/
theorem plazo_art30_cumple_art55 (cal : COGEP.Calendario) (s e : Nat)
    (h : informeTecnicoEnPlazo s e = true) : informeTecnicoEnTermino cal s e = true :=
  COGEP.plazo_dentro_de_termino cal h

/-- Al revés no: pedido un viernes (día 4), el informe entregado el viernes siguiente (día 11)
cumple el término y no el plazo. Para los proyectos de ley el modelo aplica el Art. 55, que es el
específico (I-2610). -/
theorem viernes_a_viernes :
    informeTecnicoEnTermino (COGEP.semanaHabil []) 4 11 = true ∧ informeTecnicoEnPlazo 4 11 = false := by
  decide

/-- Art. 31.1, numerales 2 y 8: la Unidad de control presupuestario informa sobre la proforma y
sobre el costo de un proyecto "en el término de cinco días". Es el mismo término del Art. 55. -/
def informePresupuestarioEnTermino (cal : COGEP.Calendario) (pedido entrega : Nat) : Bool :=
  COGEP.enTermino cal 5 pedido entrega

/-! ## Art. 56: calificación del proyecto -/

/-- Lo que el CAL revisa antes de calificar. Si la exposición de motivos es suficiente y si el
proyecto contiene vicios de inconstitucionalidad lo juzga el Consejo, y entra como dato (I-31). -/
structure RevisionDelCal where
  proyecto : ProyectoLey
  considerandos : Bool
  proponente : Proponente
  viciosDeInconstitucionalidad : Bool
  lenguajeDiscriminatorio : Bool
  fichaDeAlineacion : Bool
  deriving Repr

/-- Art. 56: "Que todas las disposiciones del proyecto se refieran a una sola materia"; "Que
contenga suficiente exposición de motivos, considerandos y articulado"; "la expresión clara de los
artículos que con la nueva ley se derogarían o se reformarían"; y los requisitos "sobre la
iniciativa legislativa". El Consejo constata "que el lenguaje utilizado en el Proyecto no sea
discriminatorio en ningún sentido y que cuente con la ficha de alineación al Plan Nacional de
Desarrollo". Si el proyecto "contiene vicios de inconstitucionalidad" se devuelve. Basta uno de los
defectos (I-2630). -/
def calificaProyecto (r : RevisionDelCal) : Bool :=
  seTramita r.proyecto && r.considerandos && puedeProponer r.proponente
    && !r.viciosDeInconstitucionalidad && !r.lenguajeDiscriminatorio && r.fichaDeAlineacion

/-- Todo proyecto calificado cumple el Art. 136 de la Constitución. -/
theorem calificado_cumple_art136 (r : RevisionDelCal) (h : calificaProyecto r = true) :
    seTramita r.proyecto = true := by
  simp only [calificaProyecto, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- La ley pide más que la Constitución: un proyecto que cumple el Art. 136 y no trae la ficha de
alineación con el Plan Nacional de Desarrollo no se califica. -/
theorem ficha_es_requisito_de_la_ley (r : RevisionDelCal) (h : r.fichaDeAlineacion = false) :
    calificaProyecto r = false := by
  simp [calificaProyecto, h]

/-- Art. 56: el CAL califica "en un plazo máximo de sesenta días, desde su presentación"; la
negativa se notifica "en el plazo máximo de cinco días"; y el proyecto calificado se remite a la
comisión "en un plazo máximo de tres días". -/
def diasParaCalificar : Nat := 60
def diasParaNotificarNegativa : Nat := 5
def diasParaRemitirALaComision : Nat := 3

/-! ## Arts. 58 y 60: primer debate -/

/-- Art. 58: la comisión informa "dentro del plazo máximo de noventa días contados a partir de la
fecha de inicio del tratamiento del proyecto de ley". Puede pedir "una prórroga de entre veinte y
máximo noventa días". "En ningún caso, la comisión especializada emitirá su informe en un plazo
menor a veinte días." Y "Si el proyecto de ley requiere una consulta prelegislativa, el trámite no
se sujetará a los plazos previstos en el presente artículo." -/
def informePrimerDebateATiempo (dias : Nat) (prorroga : Option Nat) (consultaPrelegislativa : Bool) :
    Bool :=
  consultaPrelegislativa ||
    (decide (20 ≤ dias) &&
      match prorroga with
      | none => decide (dias ≤ 90)
      | some p => decide (dias ≤ 90) || (decide (20 ≤ p) && decide (p ≤ 90) && decide (dias ≤ 90 + p)))

/-- Una prórroga que la ley no permite no perjudica al informe que sale dentro de los noventa días. -/
example : informePrimerDebateATiempo 50 (some 10) false = true ∧
    informePrimerDebateATiempo 95 (some 10) false = false := by decide

/-- Sin consulta prelegislativa, el informe sale entre el día 20 y el 180. -/
theorem informe_entre_20_y_180 (d : Nat) (p : Option Nat)
    (h : informePrimerDebateATiempo d p false = true) : 20 ≤ d ∧ d ≤ 180 := by
  cases p <;> simp [informePrimerDebateATiempo] at h <;> omega

/-- Art. 58: la ciudadanía es escuchada por "un tiempo no menor a los quince primeros días". -/
def diasParaLaCiudadania : Nat := 15

/-- El informe más rápido deja cinco días entre el cierre de la participación mínima y la firma. -/
theorem participacion_cabe_en_el_minimo (d : Nat) (p : Option Nat)
    (h : informePrimerDebateATiempo d p false = true) : diasParaLaCiudadania + 5 ≤ d := by
  have := (informe_entre_20_y_180 d p h).1
  simp only [diasParaLaCiudadania]
  omega

/-- Una prórroga de diez días no es válida: la mínima es de veinte. -/
example : informePrimerDebateATiempo 95 (some 10) false = false ∧
    informePrimerDebateATiempo 95 (some 20) false = true ∧
    informePrimerDebateATiempo 400 none true = true := by decide

/-- Art. 60: el primer debate se hace "en una sola sesión en un plazo máximo de sesenta días de
remitido el informe por la comisión", y las observaciones por escrito se reciben en la sesión "o
hasta treinta días después de concluida la sesión". -/
def primerDebateATiempo (diasDesdeElInforme : Nat) : Bool := decide (diasDesdeElInforme ≤ 60)

def observacionATiempo (diasDesdeLaSesion : Nat) : Bool := decide (diasDesdeLaSesion ≤ 30)

/-- Arts. 60 y 61: el Pleno puede archivar el proyecto "Con el voto favorable de la mayoría
absoluta", en el primero o en el segundo debate. -/
def archivaProyecto (votos miembros : Nat) : Bool := absolutaLofl votos miembros

/-- Archivar cuesta lo mismo que aprobar: con menos de 77 votos por lado, un proyecto no se aprueba
ni se archiva. -/
theorem ni_aprobado_ni_archivado :
    apruebaLey .otra 76 151 = false ∧ archivaProyecto 75 151 = false ∧ 76 + 75 = 151 := by decide

/-! ## Arts. 58.1 y 58.2: unificación y retiro -/

/-- Art. 58.1: la comisión pide unificar proyectos sobre la misma materia "hasta antes de la
aprobación del informe para segundo debate"; el Pleno acumula, con mayoría absoluta, los "que
cuenten con informe para segundo debate, cuando se trate de la misma materia". -/
def puedeUnificar (mismaMateria informeSegundoDebate autorizaElCal : Bool) (votosPleno miembros : Nat) :
    Bool :=
  mismaMateria &&
    if informeSegundoDebate then absolutaLofl votosPleno miembros else autorizaElCal

/-- Con el informe para segundo debate ya aprobado, la autorización del CAL no sirve. -/
example : puedeUnificar true true true 76 151 = false ∧ puedeUnificar true false true 0 151 = true := by
  decide

/-- Art. 58.2: el proponente retira el proyecto "por escrito y de manera motivada, siempre que no se
haya aprobado el informe para primer debate". -/
def puedeRetirar (porEscrito motivado informePrimerDebateAprobado : Bool) : Bool :=
  porEscrito && motivado && !informePrimerDebateAprobado

/-- Un proyecto que ya se puede acumular en el Pleno no se puede retirar: el informe para segundo
debate viene después del informe para primero. -/
theorem no_se_retira_con_informe (e m : Bool) : puedeRetirar e m true = false := by
  simp [puedeRetirar]

/-! ## Art. 61: segundo debate -/

/-- Art. 61: el informe para segundo debate se presenta "Dentro del plazo máximo de noventa días,
contado a partir del cierre de la sesión del Pleno", con una sola prórroga cuya duración fija la
Presidencia de la Asamblea. La ley no le pone tope (I-2611). -/
def informeSegundoDebateATiempo (dias prorroga : Nat) : Bool := decide (dias ≤ 90 + prorroga)

/-- Las observaciones escritas siempre llegan antes de que venza el informe para segundo debate: al
menos sesenta días antes. -/
theorem observaciones_antes_del_informe (d : Nat) (h : observacionATiempo d = true) (p : Nat) :
    d + 60 ≤ 90 + p := by
  simp only [observacionATiempo, decide_eq_true_eq] at h
  omega

/-- Art. 61: el segundo debate se hace "en un plazo máximo de seis meses desde la recepción del
informe"; el texto final se entrega "en el plazo máximo de ocho días desde el pedido de suspensión";
y "la votación del texto final del proyecto de ley no podrá exceder el plazo de sesenta días". Seis
meses son 180 días (I-23). -/
def segundoDebateATiempo (diasDesdeElInforme : Nat) : Bool := decide (diasDesdeElInforme ≤ 180)
def textoFinalATiempo (diasDesdeLaSuspension : Nat) : Bool := decide (diasDesdeLaSuspension ≤ 8)
def votacionATiempo (diasDesdeElSegundoDebate : Nat) : Bool := decide (diasDesdeElSegundoDebate ≤ 60)

/-- Los plazos máximos del trámite ordinario, sin prórrogas: calificación, remisión, informe, primer
debate, informe, segundo debate y votación. -/
def plazosDelTramiteOrdinario : List Nat := [60, 3, 90, 60, 90, 180, 60]

/-- Una ley ordinaria puede tardar 543 días, un año y 178 días, sin que nadie incumpla un plazo ni
pida una prórroga. -/
theorem tramite_ordinario_543_dias :
    plazosDelTramiteOrdinario.sum = 365 + 178 := by decide

/-- Art. 61: si se niega el informe de mayoría, "por decisión de la mayoría simple de sus
integrantes, podrá decidir la votación del o los informes de minoría". Se aplica el Art. 8, que
cuenta la mayoría simple sobre los presentes (I-2603). -/
def votaInformeDeMinoria (informeDeMayoriaNegado : Bool) (votos presentes : Nat) : Bool :=
  informeDeMayoriaNegado && mayoriaSimple votos presentes

/-- Poner a votar el informe de minoría puede costar 40 votos; aprobar el texto que propone, 77. -/
theorem votar_minoria_no_es_aprobarla :
    votaInformeDeMinoria true 40 77 = true ∧ apruebaLey .otra 40 151 = false := by decide

/-! ## Art. 31: codificación -/

/-- Art. 31: la comisión informa "en un plazo máximo de sesenta días"; el Pleno decide "en un solo
debate, que se realizará al menos treinta días después de distribuido el informe, y con votación de
la mayoría absoluta de sus miembros". -/
def apruebaCodificacion (diasDelInforme debates diasDesdeLaDistribucion votos miembros : Nat) : Bool :=
  decide (diasDelInforme ≤ 60) && debates == 1 && decide (30 ≤ diasDesdeLaDistribucion)
    && absolutaLofl votos miembros

/-- Codificar pide los votos de una ley, con un debate en vez de dos. -/
theorem codificar_pide_votos_de_ley (i b d v n : Nat) (m : MateriaLey)
    (h : apruebaCodificacion i b d v n = true) : apruebaLey m v n = true := by
  simp only [apruebaCodificacion, Bool.and_eq_true] at h
  exact h.2

end LeyesEcuador.FuncionLegislativa
