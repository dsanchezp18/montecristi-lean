import LeyesEcuador.Basico

/-!
# Polos de desarrollo, MIPYMES y Comité de Comercio Exterior (COPCI, Arts. 53 y 71)

Autor: Daniel Sánchez

También los artículos sin número que siguen al 50.28 (polos) y al 72 (insumos agropecuarios).
-/

namespace LeyesEcuador.COPCI

/-! ## Polos de desarrollo -/

/-- Art. innumerado-tras-50.28-2: los proyectos de conglomerados productivos deben adecuarse a los
planes de desarrollo y contar con aprobación del Consejo; pueden hacerse en cualquier parte,
"excepto en la provincia de Galápagos." -/
def conglomeradoAdmisible (enGalapagos adecuadoAlPDOT aprobadoPorElConsejo : Bool) : Bool :=
  !enGalapagos && adecuadoAlPDOT && aprobadoPorElConsejo

theorem no_en_galapagos (a b : Bool) : conglomeradoAdmisible true a b = false := rfl

structure ProyectoDePolo where
  zonificacionYUsoDeSuelo : Bool
  vocacionProductiva : Bool
  serviciosBasicos : Bool
  proyectosOEmpresasAncla : Bool
  incentivos : Bool
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-50.28-3: el proyecto contempla "zonificación, ordenamiento territorial y
uso de suelo", la vocación productiva, los servicios básicos y "contar con proyectos y/o empresas
ancla". Art. innumerado-tras-50.28-6: "deberá mencionar aquellos incentivos tributarios y no
tributarios". -/
def proyectoCompleto (p : ProyectoDePolo) : Bool :=
  p.zonificacionYUsoDeSuelo && p.vocacionProductiva && p.serviciosBasicos
    && p.proyectosOEmpresasAncla && p.incentivos

/-! ## Art. 53: clasificación de las MIPYMES -/

inductive Categoria where
  | micro
  | pequena
  | mediana
  | grande
  deriving Repr, DecidableEq

/-- Art. 53: los rangos los fija el reglamento; "En caso de inconformidad de las variables
aplicadas, el valor bruto de las ventas anuales prevalecerá sobre el número de trabajadores". -/
def categoria (porTrabajadores porVentas : Categoria) : Categoria :=
  if porTrabajadores == porVentas then porTrabajadores else porVentas

/-- El número de trabajadores nunca decide la categoría contra las ventas. -/
theorem deciden_las_ventas (t v : Categoria) : categoria t v = v := by
  cases t <;> cases v <;> rfl

/-! ## Art. 71: el Comité de Comercio Exterior -/

/-- Art. 71: el ministerio rector preside "y tendrá voto dirimente"; los delegados deben tener
"por lo menos rango de subsecretario". Se aprueba con más votos a favor que en contra y el voto
dirimente deshace el empate (I-3615). -/
def comexAprueba (aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (aFavor == enContra && presidenteAFavor)

example : comexAprueba 2 2 true = true ∧ comexAprueba 2 3 true = false := by decide

/-! ## Insumos agropecuarios (artículos sin número tras el 72) -/

inductive Toxicidad where
  | extrema
  | alta
  | menor
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-72-1: las importaciones de insumos agrobiológicos a granel se autorizan
antes "al embarque en el país de origen" y "serán prohibidos los productos extremadamente tóxicos y
altamente tóxicos". -/
def importacionDeInsumoAdmisible (t : Toxicidad) (autorizadaAntesDelEmbarque : Bool) : Bool :=
  autorizadaAntesDelEmbarque && t == .menor

/-- Art. innumerado-tras-72-2: las asociaciones agrícolas o de la economía popular y solidaria
tienen "una exoneración del 50% de la tasa de registro y de importación del producto." -/
def tasaDeRegistro (asociacion : Bool) (tasa : Nat) : Nat :=
  if asociacion then tasa - porcentaje 50 tasa else tasa

example : tasaDeRegistro true (usd 100) = usd 50 := by decide

end LeyesEcuador.COPCI
