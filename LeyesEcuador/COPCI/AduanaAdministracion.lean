import LeyesEcuador.Basico

/-!
# El Servicio Nacional de Aduana (COPCI, Arts. 215, 216, 218, 221, 224 y 225)

Autor: Daniel Sánchez

Los requisitos y la delegación de la Dirección
General, la suspensión por propiedad intelectual, la responsabilidad por demoras y el acceso a la
información.
-/

namespace LeyesEcuador.COPCI

/-- Requisitos de la Dirección General. -/
structure Candidatura where
  ecuatoriano : Bool
  derechosPoliticos : Bool
  tituloDeTercerNivel : Bool
  preparacionYExperienciaEnElArea : Bool
  deriving Repr, DecidableEq

/-- Art. 215: "Ser ecuatoriano y estar en goce de los derechos políticos", "Haber obtenido título
profesional de tercer nivel" y "Poseer alta preparación profesional y experiencia en comercio
exterior, administración, o aéreas relacionadas". -/
def puedeDirigirLaAduana (c : Candidatura) : Bool :=
  c.ecuatoriano && c.derechosPoliticos && c.tituloDeTercerNivel &&
    c.preparacionYExperienciaEnElArea

/-- Las atribuciones del Art. 216, de la letra a) a la m). -/
inductive Atribucion where
  | a | b | c | d | e | f | g | h | i | j | k | l | m
  deriving Repr, DecidableEq

/-- Art. 216: "Todas las atribuciones aquí descritas serán delegables, con excepción de las
señaladas en el literal l)." La letra l) es la de expedir reglamentos, manuales y tasas. -/
def esDelegable : Atribucion → Bool
  | .l => false
  | _ => true

theorem solo_l_no_se_delega (x : Atribucion) : esDelegable x = false ↔ x = .l := by
  cases x <;> simp [esDelegable]

/-- Art. 218, letra r): la dirección distrital suspende "por un máximo de 5 días" importaciones o
exportaciones con indicios de violar la propiedad intelectual, "informando de inmediato a la
autoridad competente" y también a los titulares de los derechos. -/
def suspensionPorPropiedadIntelectualValida
    (indicios informaALaAutoridad informaALosTitulares : Bool) (dias : Nat) : Bool :=
  indicios && informaALaAutoridad && informaALosTitulares && decide (dias ≤ 5)

/-- Art. 221: en demoras injustificadas imputables a la aduana, "los gastos de almacenaje y/o
demoraje serán restituidos por la institución". -/
def restitucion (demoraInjustificadaImputable : Bool) (almacenaje demoraje : Centavos) :
    Centavos :=
  if demoraInjustificadaImputable then almacenaje + demoraje else 0

/-- Art. 221: lo restituido se repite contra el servidor negligente o doloso "hasta un máximo de
una remuneración mensual unificada de dicho servidor". -/
def repeticion (negligenciaODolo : Bool) (restituido remuneracion : Nat) : Nat :=
  if negligenciaODolo then min restituido remuneracion else 0

theorem repeticion_topada (n : Bool) (r s : Nat) :
    repeticion n r s ≤ s ∧ repeticion n r s ≤ r := by
  unfold repeticion
  split <;> omega

inductive Cargo where
  | direccionGeneralOSubrogante
  | nivelJerarquicoSuperior
  | otro
  deriving Repr, DecidableEq

inductive Fuero where
  | corteNacional
  | corteProvincial
  | ordinario
  deriving Repr, DecidableEq

/-- Art. 221: la Dirección General y quien la subrogue tienen "fuero penal de Corte Nacional de
Justicia"; "los servidores del nivel jerárquico superior tendrán fuero penal de Corte
Provincial". -/
def fuero : Cargo → Fuero
  | .direccionGeneralOSubrogante => .corteNacional
  | .nivelJerarquicoSuperior => .corteProvincial
  | .otro => .ordinario

/-- Art. 224: al pedir información se concede "un término improrrogable que no podrá exceder de
quince días". -/
def terminoDeRequerimientoValido (dias : Nat) : Bool := decide (dias ≤ 15)

/-- Art. 225: los servidores públicos que no entreguen la información "o que pongan obstáculos o
interferencias para obtenerlas, serán sancionados con la destitución de sus cargos". -/
def causaDestitucion (noEntrega obstaculiza : Bool) : Bool := noEntrega || obstaculiza

end LeyesEcuador.COPCI
