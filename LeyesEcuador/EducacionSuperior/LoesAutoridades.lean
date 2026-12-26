import LeyesEcuador.Constitucion.Elecciones
import LeyesEcuador.EducacionSuperior.LoesPersonalAcademico

/-!
# Rector, vicerrectores y autoridades académicas (Ley Orgánica de Educación Superior, Arts. 48, 49, 51 a 54, 65, 69, 108.2 y 115.7 a 115.10)

Autor: Daniel Sánchez

Quién puede ser rector, vicerrector o autoridad académica en las
universidades, escuelas politécnicas, institutos y conservatorios; cuánto dura
en el cargo; cuántas veces puede repetirlo, y quién reemplaza al rector.

La excepción para las autoridades en funciones que van a la reelección alcanza
solo a las dos obras recientes (I-2404). En las universidades de artes, la
trayectoria reconocida reemplaza al conteo de obras (I-2405). Donde la ley pide
grado de maestría basta uno superior (I-2406). Para autoridad académica basta
una obra reciente (I-2407). En los conservatorios la trayectoria reemplaza al
cuarto nivel, no al título profesional (I-2408). En el instituto de una
universidad designa el órgano colegiado superior (I-2431). Los años se cuentan completos.

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. La reforma del R.O.-S. 297, 2-VIII-2018,
sustituyó o agregó estos artículos. La Corte Constitucional negó la
inconstitucionalidad de los Arts. 48, 51 y 53 en la sentencia 12-11-IN/20 (ver
`docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Requisitos -/

/-- El grado más alto que tiene la persona, registrado y reconocido. -/
inductive GradoAcademico where
  | sinTercerNivel
  | tercerNivel
  | especializacion
  | maestria
  | doctorado
  deriving DecidableEq, Repr

/-- Orden de los grados. Cuando la ley pide maestría, basta un grado superior
(I-2406). -/
def GradoAcademico.orden : GradoAcademico → Nat
  | .sinTercerNivel => 0
  | .tercerNivel => 1
  | .especializacion => 2
  | .maestria => 3
  | .doctorado => 4

def GradoAcademico.alMenosDe (g minimo : GradoAcademico) : Bool :=
  decide (minimo.orden ≤ g.orden)

/-- Lo que se comprueba de quien aspira a un cargo de autoridad. -/
structure AspiranteAAutoridad where
  goceDeDerechosDeParticipacion : Bool
  grado : GradoAcademico
  tituloProfesional : Bool
  /-- Trayectoria artística (o trayectoria, en los institutos) reconocida. -/
  trayectoriaReconocida : Bool
  /-- Años de gestión educativa superior, o de experiencia equivalente. -/
  aniosGestion : Nat
  /-- Obras de relevancia o artículos indexados en su especialidad. -/
  obras : Nat
  obrasUltimosCincoAnios : Nat
  /-- Rector o vicerrector en funciones que se postula a la reelección. -/
  enFuncionesYVaAReeleccion : Bool
  /-- Fue designado docente cuando ya regía la ley de 2010 (R.O.-S. 298, 12-X-2010). -/
  designadoDocenteDesdeLaLoes2010 : Bool
  accedioPorConcursoOMeritos : Bool
  aniosDocencia : Nat
  /-- Años de docencia o de investigación, sin contar dos veces el mismo año. -/
  aniosDocenciaOInvestigacion : Nat
  aniosTitular : Nat
  aniosTitularATiempoCompleto : Nat
  ejercicioConProbidad : Bool
  deriving DecidableEq, Repr

/-- Art. 49, literal d: "Haber realizado o publicado al menos seis obras de
relevancia o artículos indexados en su campo de especialidad, dos de los cuales
debieron ser producidos en los últimos cinco años, con excepción de los
rectores o rectoras y vicerrectores o vicerrectoras en funciones, que se
postulan a la reelección." La excepción se aplica a las dos obras recientes
(I-2404). En artes "se tomará como referencia la trayectoria y méritos
artísticos" (I-2405). -/
def produccionParaRector (artes : Bool) (a : AspiranteAAutoridad) : Bool :=
  if artes then a.trayectoriaReconocida
  else decide (6 ≤ a.obras) &&
    (decide (2 ≤ a.obrasUltimosCincoAnios) || a.enFuncionesYVaAReeleccion)

/-- Art. 49: requisitos para ser rector. Literal b: "Tener grado académico de
doctor (PhD o su equivalente)" o trayectoria artística en las universidades de
artes. Literal c: "Tener experiencia de al menos cinco años en gestión
educativa universitaria o experiencia equivalente en gestión". Literal e:
"Haber accedido a la docencia por concurso público de merecimientos y
oposición, u otro proceso de selección basado en méritos". Literal f: "Tener
experiencia en docencia o en investigación por al menos cinco años, tres de
los cuales deberán haber sido ejercidos en calidad de profesor universitario o
politécnico titular a tiempo completo".

Art. 211 (Disposición Transitoria Décima Tercera, en la copia después de ese
artículo): el literal e "continuará siendo aplicable a los docentes que hayan sido
designados a partir de la vigencia de la Ley Orgánica de Educación Superior de
2010". A los anteriores no se les pide
(I-2434). -/
def requisitosRector (artes : Bool) (a : AspiranteAAutoridad) : Bool :=
  a.goceDeDerechosDeParticipacion &&
    (a.grado == .doctorado || (artes && a.trayectoriaReconocida)) &&
    decide (5 ≤ a.aniosGestion) && produccionParaRector artes a &&
    (!a.designadoDocenteDesdeLaLoes2010 || a.accedioPorConcursoOMeritos) &&
    decide (5 ≤ a.aniosDocenciaOInvestigacion) &&
    decide (3 ≤ a.aniosTitularATiempoCompleto) && a.ejercicioConProbidad

/-- Art. 51: requisitos del vicerrector administrativo. "Tener título
profesional y grado académico de maestría", "Tener experiencia de al menos
cinco años en gestión educativa universitaria o experiencia equivalente en
gestión" y "Tener experiencia de docente de al menos cinco años". En las
universidades de artes "se tomará en cuenta la trayectoria y méritos
artísticos": la ley no dice qué requisito reemplazan y el modelo no lo
incluye (I-2405). -/
def requisitosVicerrectorAdministrativo (a : AspiranteAAutoridad) : Bool :=
  a.goceDeDerechosDeParticipacion && a.tituloProfesional && a.grado.alMenosDe .maestria &&
    decide (5 ≤ a.aniosGestion) && decide (5 ≤ a.aniosDocencia)

/-- Clases de vicerrector del Art. 51. -/
inductive TipoDeVicerrector where
  | academico
  | administrativo
  | otro
  deriving DecidableEq, Repr

/-- Art. 51: las universidades "contarán con un Vicerrector que cumpla con los
mismos requisitos que para ser Rector"; el administrativo tiene los suyos, y
los "vicerrectores diferentes al Académico y Administrativo, deberán cumplir al
menos los requisitos para ser profesor titular principal" (Art. 150). -/
def requisitosVicerrector (tipo : TipoDeVicerrector) (artes : Bool)
    (a : AspiranteAAutoridad) (t : AspiranteATitular) : Bool :=
  match tipo with
  | .academico => requisitosRector artes a
  | .administrativo => requisitosVicerrectorAdministrativo a
  | .otro => requisitosTitularPrincipal t

/-- Art. 54: la autoridad académica necesita "título profesional y grado
académico de maestría o doctorado" (en artes, "contar con trayectoria artística
reconocida"), "Haber realizado o publicado obras de relevancia o artículos
indexados en su campo de especialidad, en los últimos cinco años" y "Acreditar
experiencia docente de al menos cinco años, en calidad de profesora o profesor
universitario o politécnico titular". Basta una obra (I-2407). -/
def requisitosAutoridadAcademica (artes : Bool) (a : AspiranteAAutoridad) : Bool :=
  a.goceDeDerechosDeParticipacion &&
    ((a.tituloProfesional && a.grado.alMenosDe .maestria) ||
      (artes && a.trayectoriaReconocida)) &&
    decide (1 ≤ a.obrasUltimosCincoAnios) && decide (5 ≤ a.aniosTitular)

/-- Un aspirante que cumple justo los mínimos del Art. 49. -/
def rectorJusto : AspiranteAAutoridad where
  goceDeDerechosDeParticipacion := true
  grado := .doctorado
  tituloProfesional := true
  trayectoriaReconocida := false
  aniosGestion := 5
  obras := 6
  obrasUltimosCincoAnios := 2
  enFuncionesYVaAReeleccion := false
  designadoDocenteDesdeLaLoes2010 := true
  accedioPorConcursoOMeritos := true
  aniosDocencia := 3
  aniosDocenciaOInvestigacion := 5
  aniosTitular := 3
  aniosTitularATiempoCompleto := 3
  ejercicioConProbidad := true

/-- Con una obra reciente menos, solo la autoridad en funciones pasa. Con cinco
obras no pasa ni siquiera ella. -/
example : requisitosRector false rectorJusto = true ∧
    requisitosRector false { rectorJusto with obrasUltimosCincoAnios := 1 } = false ∧
    requisitosRector false { rectorJusto with
      obrasUltimosCincoAnios := 0, enFuncionesYVaAReeleccion := true } = true ∧
    requisitosRector false { rectorJusto with
      obras := 5, enFuncionesYVaAReeleccion := true } = false := by decide

/-- El docente que no accedió por concurso no puede ser rector si lo designaron
con la ley de 2010 vigente, y sí puede si es anterior. -/
example : requisitosRector false { rectorJusto with
      accedioPorConcursoOMeritos := false } = false ∧
    requisitosRector false { rectorJusto with
      accedioPorConcursoOMeritos := false,
      designadoDocenteDesdeLaLoes2010 := false } = true := by decide

/-- Cumplir para rector no alcanza para decano ni para vicerrector
administrativo: el rector puede tener tres años de docente y dos de
investigador, y los otros dos cargos piden cinco años de docencia. -/
theorem rector_no_implica_decano_ni_administrativo :
    requisitosRector false rectorJusto = true ∧
      requisitosAutoridadAcademica false rectorJusto = false ∧
      requisitosVicerrectorAdministrativo rectorJusto = false := by decide

/-! ## Arts. 48, 51 y 53: períodos -/

/-- Art. 48: el rector "durará en el ejercicio de su cargo cinco años". Art.
51: "El vicerrector o vicerrectores durarán en sus funciones cinco años y
podrán ser reelegidos por una sola vez." -/
def aniosDelPeriodo : Nat := 5

/-- Art. 48: "Podrá ser reelegido, consecutivamente o no, por una sola vez."
Art. 51: los vicerrectores "podrán ser reelegidos por una sola vez". Art. 53:
las autoridades académicas "podrán ser designadas para un segundo período por
una sola vez". `periodosPrevios` cuenta todos los períodos ya ejercidos en ese
cargo, seguidos o no. -/
def puedeSerAutoridadOtraVez (periodosPrevios : Nat) : Bool := decide (periodosPrevios ≤ 1)

/-- Es el mismo límite que el Art. 114 de la Constitución pone a las
autoridades de elección popular. -/
theorem reeleccion_como_art114 (n : Nat) :
    puedeSerAutoridadOtraVez n = Constitucion.puedeReelegirseArt114 n := rfl

/-- Nadie es rector más de diez años: si empieza un período con permiso de la
ley, los años ya ejercidos más los de ese período no pasan de diez. -/
theorem a_lo_sumo_diez_anios (periodosPrevios : Nat)
    (h : puedeSerAutoridadOtraVez periodosPrevios = true) :
    (periodosPrevios + 1) * aniosDelPeriodo ≤ 10 := by
  simp only [puedeSerAutoridadOtraVez, decide_eq_true_eq] at h
  unfold aniosDelPeriodo
  omega

/-! ## Art. 52: reemplazo del rector -/

/-- Quién puede reemplazar al rector. -/
inductive Reemplazo where
  | vicerrectorAcademico
  | decanoMasAntiguo
  | nadie
  deriving DecidableEq, Repr

/-- Art. 52: el estatuto regula el reemplazo "por parte de las y los
vicerrectores Académicos o a falta de éstos, por decanos según criterio de
mayor antigüedad en la institución", en los casos de las leyes de la
Contraloría y del Servicio Público. Cada decano se da por sus años de
antigüedad. -/
def reemplazoDelRector (hayVicerrectorAcademico : Bool) (antiguedadDecanos : List Nat) :
    Reemplazo :=
  if hayVicerrectorAcademico then .vicerrectorAcademico
  else if antiguedadDecanos.isEmpty then .nadie else .decanoMasAntiguo

/-- Art. 51: "El Vicerrector Administrativo no podrá subrogar o reemplazar al
Rector." -/
def vicerrectorPuedeSubrogar : TipoDeVicerrector → Bool
  | .administrativo => false
  | .academico => true
  | .otro => false

/-- El único vicerrector que reemplaza al rector es el que cumple los
requisitos de rector. -/
theorem quien_subroga_cumple_para_rector (tipo : TipoDeVicerrector) (artes : Bool)
    (a : AspiranteAAutoridad) (t : AspiranteATitular) (h : vicerrectorPuedeSubrogar tipo = true)
    (hr : requisitosVicerrector tipo artes a t = true) : requisitosRector artes a = true := by
  cases tipo <;> simp_all [vicerrectorPuedeSubrogar, requisitosVicerrector]

/-! ## Institutos y conservatorios -/

/-- Art. 108.2: rector de conservatorio superior. "Tener título profesional y
título de grado académico de cuarto nivel o reconocimiento de trayectoria",
"Acreditar experiencia de al menos cinco años en gestión educativa superior o
experiencia equivalente en gestión" y "Haber accedido a la docencia por
concurso público de merecimientos y oposición en cualquier institución de
educación superior". La trayectoria se lee como alternativa al cuarto nivel, no
al título profesional (I-2408). -/
def requisitosRectorConservatorio (a : AspiranteAAutoridad) (concursoPublico : Bool) : Bool :=
  a.goceDeDerechosDeParticipacion && a.tituloProfesional &&
    (a.grado.alMenosDe .especializacion || a.trayectoriaReconocida) &&
    decide (5 ≤ a.aniosGestion) && concursoPublico

/-- Art. 115.7: rector o vicerrector de instituto superior. "Tener título
profesional y grado académico de maestría o superior", "Acreditar experiencia
de al menos cinco años en gestión educativa superior o experiencia equivalente
en gestión", "Tener experiencia de al menos tres años en docencia o
investigación en instituciones de educación superior" y "Haber ganado el
concurso público de merecimientos para el cargo en el caso de los institutos
públicos que no sean de una universidad o escuela politécnica". -/
def requisitosRectorInstituto (a : AspiranteAAutoridad)
    (institutoPublico deUniversidad ganoConcursoParaElCargo : Bool) : Bool :=
  a.goceDeDerechosDeParticipacion && a.tituloProfesional && a.grado.alMenosDe .maestria &&
    decide (5 ≤ a.aniosGestion) && decide (3 ≤ a.aniosDocenciaOInvestigacion) &&
    (!(institutoPublico && !deUniversidad) || ganoConcursoParaElCargo)

/-- Art. 115.9: autoridad académica de instituto. "Tener título de tercer nivel
o un reconocimiento equivalente sobre la base de su trayectoria" y "Tener
experiencia de al menos cinco años en gestión educativa superior o experiencia
equivalente en gestión". -/
def requisitosAcademicaInstituto (a : AspiranteAAutoridad) : Bool :=
  a.goceDeDerechosDeParticipacion &&
    (a.grado.alMenosDe .tercerNivel || a.trayectoriaReconocida) && decide (5 ≤ a.aniosGestion)

/-- Art. 115.10: autoridad académica de instituto superior universitario.
"Tener experiencia de al menos tres años en gestión educativa superior o
experiencia equivalente en gestión" y "Tener experiencia de al menos dos años en
docencia o investigación". -/
def requisitosAcademicaInstitutoUniversitario (a : AspiranteAAutoridad) : Bool :=
  a.goceDeDerechosDeParticipacion && a.grado.alMenosDe .tercerNivel &&
    decide (3 ≤ a.aniosGestion) && decide (2 ≤ a.aniosDocenciaOInvestigacion)

/-- Quien cumple para rector de universidad (que no sea de artes) y tiene
título profesional cumple para rector de un instituto particular, y también
para autoridad académica de cualquiera de los dos tipos de instituto. -/
theorem rector_de_universidad_sirve_en_instituto (a : AspiranteAAutoridad) (u g : Bool)
    (h : requisitosRector false a = true) (ht : a.tituloProfesional = true) :
    requisitosRectorInstituto a false u g = true ∧ requisitosAcademicaInstituto a = true ∧
      requisitosAcademicaInstitutoUniversitario a = true := by
  simp only [requisitosRector, Bool.and_eq_true, decide_eq_true_eq, Bool.false_and,
    Bool.or_false, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, h6⟩, _⟩, _⟩ := h
  have a1 : decide (3 ≤ a.aniosDocenciaOInvestigacion) = true := by simp; omega
  have a2 : decide (2 ≤ a.aniosDocenciaOInvestigacion) = true := by simp; omega
  have a3 : decide (3 ≤ a.aniosGestion) = true := by simp; omega
  simp [requisitosRectorInstituto, requisitosAcademicaInstituto,
    requisitosAcademicaInstitutoUniversitario, GradoAcademico.alMenosDe, GradoAcademico.orden,
    h1, h2, h3, ht, a1, a2, a3]

/-- El instituto superior universitario pide menos gestión a sus autoridades
académicas que el instituto común: con tres años de gestión se puede ser
autoridad en el primero y no en el segundo. -/
theorem universitario_pide_menos_gestion :
    let a := { rectorJusto with aniosGestion := 3 }
    requisitosAcademicaInstitutoUniversitario a = true ∧
      requisitosAcademicaInstituto a = false := by decide

/-! ## Arts. 65, 69 y 115.8: quién designa y cómo se llama -/

inductive PromotorDelInstituto where
  | publicoSinUniversidad
  | particular
  | universidadOPolitecnica
  deriving DecidableEq, Repr

inductive QuienDesigna where
  /-- "previo concurso de méritos y oposición", según el Art. 115.8. -/
  | organoRectorPrevioConcurso
  | segunLaLeyYElEstatuto
  | organoColegiadoSuperiorDeLaUniversidad
  deriving DecidableEq, Repr

/-- Art. 115.8: el rector de un instituto de promoción pública "será designado por
órgano rector de la política pública de educación superior, previo concurso de
méritos y oposición"; el de uno particular, "conforme lo establecido en esta ley y
sus respectivos estatutos"; y si es iniciativa de una universidad, "la
designación le corresponde al Órgano Colegiado Superior". El Art. 65
permite que en este último caso designen "el máximo órgano académico superior o
por el rector de la universidad o escuela politécnica a la que pertenecieren"
(I-2431). -/
def quienDesignaAlRectorDelInstituto : PromotorDelInstituto → QuienDesigna
  | .publicoSinUniversidad => .organoRectorPrevioConcurso
  | .particular => .segunLaLeyYElEstatuto
  | .universidadOPolitecnica => .organoColegiadoSuperiorDeLaUniversidad

/-- Art. 69: las instituciones "no podrán dar a la máxima autoridad ejecutiva una
denominación diferente a la de Rector". -/
def denominacionValida (cargo : String) : Bool := cargo == "Rector" || cargo == "Rectora"

end LeyesEcuador.EducacionSuperior
