import LeyesEcuador.CodigoDemocracia.Candidaturas
import LeyesEcuador.Constitucion.FuncionEjecutiva
import LeyesEcuador.Constitucion.Participacion
import LeyesEcuador.Coplafip.CoplafipPlanificacion

/-!
# Instancias de participación y presupuesto participativo (Ley Orgánica de Participación Ciudadana, Arts. 47, 49, 51, 52, 63, 65, 66, 70 y 71)

Autor: Daniel Sánchez

Quiénes integran cada espacio de participación, cuántas veces al año se convoca y qué proporción de
ciudadanía necesita. El 30 % que la ley pide en los consejos locales de planificación se compara con
la composición que fija el Código de Planificación (COPLAFIP, Art. 28): en los municipios se cumple
exactamente, sin un puesto de margen.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Art. 47: consejos nacionales para la igualdad -/

/-- Art. 47: los consejos "serán instancias integradas paritariamente por representantes del Estado
y de la sociedad civil; estarán presididos por quien represente a la Función Ejecutiva". -/
def consejoDeIgualdadConforme (sociedadCivil estado : Nat) (presideLaFuncionEjecutiva : Bool) :
    Bool :=
  integracionParitaria sociedadCivil estado && presideLaFuncionEjecutiva

/-- La integración es la del Art. 157 de la Constitución. -/
theorem consejo_conforme_es_paritario (c e : Nat) (p : Bool)
    (h : consejoDeIgualdadConforme c e p = true) : integracionParitaria c e = true := by
  simp only [consejoDeIgualdadConforme, Bool.and_eq_true] at h
  exact h.1

/-! ## Art. 49: representantes ante el Consejo Nacional de Planificación -/

/-- Un puesto de representación: la región, y el sexo de principal y alterno. -/
structure PuestoRegional where
  region : Nat
  principal : Sexo
  alterno : Sexo
  deriving Repr, DecidableEq

/-- Art. 49, numeral 6: "Elegir, entre sus miembros, a cuatro representantes ciudadanos principales,
uno por cada región geográfica del país, y sus alternas o alternos". Art. 49, numeral 6: la elección
"garantizará la paridad de género entre principales y alternos". Se lee por pareja: principal y
alterno de cada región son de distinto sexo (I-2715). Las regiones se numeran de 0 a 3 y la lista puede
ir en cualquier orden. -/
def eleccionRegionalValida (puestos : List PuestoRegional) : Bool :=
  puestos.length == 4 && [0, 1, 2, 3].all (fun r => puestos.any (fun p => p.region == r))
    && puestos.all (fun p => CodigoDemocracia.binomioParitario p.principal p.alterno)

/-- Art. 49, numeral 6: los representantes "durarán en sus funciones cuatro años". Art. 49, numeral
6: "A mitad de periodo, las alternas y los alternos se principalizarán." Quién ocupa el puesto en
cada año, contado desde 1. -/
def ocupaElPuesto (p : PuestoRegional) (anio : Nat) : Option Sexo :=
  if 1 ≤ anio && anio ≤ 2 then some p.principal
  else if anio ≤ 4 && 3 ≤ anio then some p.alterno
  else none

/-- Con parejas de distinto sexo y el relevo a mitad de período, cada región tiene dos años de
representación de una mujer y dos de un hombre, sea quien sea principal. -/
theorem relevo_reparte_el_periodo (r : Nat) (a b : Sexo)
    (h : CodigoDemocracia.binomioParitario a b = true) :
    ([1, 2, 3, 4].filter (fun y => ocupaElPuesto ⟨r, a, b⟩ y == some .mujer)).length = 2 := by
  cases a <;> cases b <;> simp_all [CodigoDemocracia.binomioParitario, ocupaElPuesto]

example : eleccionRegionalValida
    [⟨0, .mujer, .hombre⟩, ⟨1, .hombre, .mujer⟩, ⟨2, .mujer, .hombre⟩, ⟨3, .hombre, .mujer⟩]
      = true := by decide
example : eleccionRegionalValida
    [⟨1, .mujer, .hombre⟩, ⟨0, .hombre, .mujer⟩, ⟨2, .mujer, .hombre⟩, ⟨3, .hombre, .mujer⟩]
      = true := by decide
example : eleccionRegionalValida [⟨0, .mujer, .hombre⟩, ⟨1, .hombre, .mujer⟩] = false := by decide

/-- Dos representantes de una misma región dejan a otra sin el suyo. -/
example : eleccionRegionalValida
    [⟨0, .mujer, .hombre⟩, ⟨1, .hombre, .mujer⟩, ⟨2, .mujer, .hombre⟩, ⟨2, .hombre, .mujer⟩]
      = false := by decide

/-! ## Arts. 51, 52 y 65: convocatorias -/

/-- Los espacios que la ley manda convocar cada año. -/
inductive EspacioConvocado where
  | asambleaPlurinacional
  | consejoSectorial
  | instanciaLocal
  deriving Repr, DecidableEq

/-- Art. 51: la Asamblea se convoca "al menos dos veces por año: al momento de la elaboración del
Plan Nacional de Desarrollo y en la evaluación del cumplimiento de éste". Art. 52: "las carteras de
Estado convocarán, al menos dos veces por año, a los consejos ciudadanos sectoriales". Art. 65: la
máxima autoridad local convoca "cuando se requiera para cumplir con sus finalidades; en ningún caso,
menos de tres veces en el año". -/
def convocatoriasMinimas : EspacioConvocado → Nat
  | .asambleaPlurinacional => 2
  | .consejoSectorial => 2
  | .instanciaLocal => 3

def convocatoriasSuficientes (e : EspacioConvocado) (enElAnio : Nat) : Bool :=
  convocatoriasMinimas e ≤ enElAnio

example : convocatoriasSuficientes .instanciaLocal 2 = false := by decide
example : convocatoriasSuficientes .consejoSectorial 2 = true := by decide

/-- Art. 51: la Asamblea "Podrá autoconvocarse si así lo requiriere, por pedido de la mayoría simple
de sus integrantes." Art. 52: "A partir de la primera convocatoria, estos podrán autoconvocarse las
veces que crean necesario, por pedido de la mayoría simple de sus integrantes." Como se cuenta sobre
los integrantes, la mayoría simple es más de la mitad de ellos (I-2716). Los consejos sectoriales
necesitan además una primera convocatoria oficial; de las instancias locales la ley no dice que se
autoconvoquen. -/
def puedeAutoconvocarse (e : EspacioConvocado) (yaFueConvocado : Bool) (piden integrantes : Nat) :
    Bool :=
  match e with
  | .asambleaPlurinacional => mayoriaAbsoluta piden integrantes
  | .consejoSectorial => yaFueConvocado && mayoriaAbsoluta piden integrantes
  | .instanciaLocal => false

/-- Una cartera de Estado que nunca convoca a su consejo sectorial también impide que se
autoconvoque, aunque lo pidan todos. -/
theorem sin_primera_convocatoria_no_hay_consejo (p i : Nat) :
    puedeAutoconvocarse .consejoSectorial false p i = false := rfl

/-! ## Art. 63: fondos para las asambleas locales -/

/-- Lo que se mira de una asamblea local que pide fondos. -/
structure AsambleaLocal where
  aniosDeExistenciaContinua : Nat
  alternabilidadIntegra : Bool
  participanSectoresDeLaSociedad : Bool
  equidadDeGeneroYGeneracional : Bool
  interculturalidadYDiversidad : Bool
  transparenciaYRendicion : Bool
  deriving Repr

/-- Art. 63, numeral 1: "Existencia continua de la asamblea, mínimo dos años". Art. 63, numeral 2:
"Alternabilidad íntegra de su dirigencia". Art. 63, numeral 3: "Participación en la asamblea de
actoras, actores y sectores de la sociedad". Art. 63, numeral 4: "Equidad de género y generacional
de las integrantes y los integrantes, así como, de las directivas". Art. 63, numeral 5:
"Interculturalidad y diversidad territorial". Art. 63, numeral 6: "Prácticas de transparencia y
rendición de cuentas". Los seis criterios se exigen juntos (I-2717). -/
def puedeRecibirFondos (a : AsambleaLocal) : Bool :=
  2 ≤ a.aniosDeExistenciaContinua && a.alternabilidadIntegra && a.participanSectoresDeLaSociedad
    && a.equidadDeGeneroYGeneracional && a.interculturalidadYDiversidad
    && a.transparenciaYRendicion

example : puedeRecibirFondos ⟨1, true, true, true, true, true⟩ = false := by decide
example : puedeRecibirFondos ⟨2, true, true, true, true, true⟩ = true := by decide

/-! ## Art. 65: instancias locales de participación -/

/-- Art. 65: "Estarán integradas por autoridades electas, representantes del régimen dependiente y
representantes de la sociedad en el ámbito territorial de cada nivel de gobierno." Con esa
composición y las tres convocatorias, la instancia funciona conforme a la ley. -/
def instanciaLocalConforme (autoridades dependiente sociedad convocatorias : Nat) : Bool :=
  instanciaParticipacionConforme autoridades dependiente sociedad
    && convocatoriasSuficientes .instanciaLocal convocatorias

/-- La Constitución (Art. 100) fija los tres grupos y no dice cada cuánto se reúnen: una instancia
bien integrada que se convoca dos veces al año cumple la Constitución y no la ley. -/
theorem la_ley_agrega_la_frecuencia :
    instanciaParticipacionConforme 2 1 3 = true ∧ instanciaLocalConforme 2 1 3 2 = false := by
  decide

/-! ## Art. 66: consejos locales de planificación -/

/-- Art. 66: "Estos consejos estarán integrados por, al menos un treinta por ciento (30%) de
representantes de la ciudadanía." -/
def cuotaCiudadana (ciudadania total : Nat) : Bool := alMenos 30 100 ciudadania total

/-- Los delegados de las instancias de participación en el consejo que fija el Art. 28 del
COPLAFIP: tres en todos los niveles. -/
def delegadosCiudadanosCoplafip : Nat := 3

/-- La composición del COPLAFIP cumple el 30 % en todos los niveles que tienen consejo. -/
theorem coplafip_cumple_la_cuota (n : NivelGobierno) (t : Nat)
    (h : Coplafip.integrantesDelConsejo n = some t) :
    cuotaCiudadana delegadosCiudadanosCoplafip t = true := by
  cases n <;> simp_all [Coplafip.integrantesDelConsejo] <;> subst h <;> decide

/-- En el municipio la cuota es exacta: son 3 de 10. Agregar un solo puesto oficial, sin otro
ciudadano, la incumple. -/
theorem municipio_sin_margen :
    Coplafip.integrantesDelConsejo .municipal = some 10 ∧
      cuotaCiudadana delegadosCiudadanosCoplafip 10 = true ∧
      cuotaCiudadana delegadosCiudadanosCoplafip 11 = false := by decide

/-! ## Arts. 70 y 71: presupuesto participativo -/

/-- Art. 70: la autoridad "iniciará el proceso de deliberación pública para la formulación de los
presupuestos con anterioridad a la elaboración del proyecto de presupuesto". Las fechas son días. -/
def deliberacionOportuna (inicioDeLaDeliberacion inicioDelProyecto : Nat) : Bool :=
  inicioDeLaDeliberacion < inicioDelProyecto

example : deliberacionOportuna 10 10 = false := by decide

/-- Art. 71: es deber "formular los presupuestos anuales articulados a los planes de desarrollo en
el marco de una convocatoria abierta a la participación de la ciudadanía" y "brindar información y
rendir cuentas de los resultados de la ejecución presupuestaria". Art. 71: "El incumplimiento de
estas disposiciones generará responsabilidades de carácter político y administrativo." -/
def generaResponsabilidad (articuladoAlPlan convocatoriaAbierta informaYRindeCuentas : Bool) :
    Bool :=
  !(articuladoAlPlan && convocatoriaAbierta && informaYRindeCuentas)

theorem basta_un_incumplimiento (a c : Bool) : generaResponsabilidad a c false = true := by
  simp [generaResponsabilidad]

end LeyesEcuador.ParticipacionCiudadana
