import LeyesEcuador.Constitucion.Ambiente

/-!
# Áreas protegidas, servidumbres y geoparques (Código Orgánico del Ambiente, Arts. 37, 48 a 50, 53 a 55, 61 y 63H)

Autor: Daniel Sánchez

Qué puede hacer el propietario dentro de un área protegida, quién puede legalizar tierras, las
obras excepcionales, la prohibición extractiva y los requisitos de un geoparque. La prohibición
extractiva y la de extranjeros se definen con los Arts. 405 y 407 de la Constitución.
-/

namespace LeyesEcuador.CodigoAmbiente

open Constitucion (Zona extraccionPermitida mineriaMetalicaPermitida puedeAdquirirEnAreaProtegida)

inductive ActoSobreLaTierra where
  | enajenar
  | fraccionar
  | transmitirPorSucesion
  | invadir
  | fraccionarLaDeclaratoria
  deriving Repr, DecidableEq

/-- Art. 37: los propietarios y posesionarios "que lo sean desde antes de la declaratoria de la
misma, mantendrán su derecho a enajenar, fraccionar y transmitir por sucesión estos derechos
sobre estas tierras" y "Se prohíbe el fraccionamiento de la declaratoria de áreas protegidas."
Art. 49: "Se prohíbe la invasión o cualquier tipo de ocupación ilegal con cualquier fin". Las
restricciones constitucionales a las tierras comunitarias y quien adquiere derechos después de la
declaratoria quedan fuera (I-3802). -/
def permitidoEnAreaProtegida (titularDesdeAntes : Bool) : ActoSobreLaTierra → Bool
  | .enajenar | .fraccionar | .transmitirPorSucesion => titularDesdeAntes
  | .invadir | .fraccionarLaDeclaratoria => false

theorem la_invasion_nunca (t : Bool) : permitidoEnAreaProtegida t .invadir = false := rfl

/-- Art. 48: las comunidades dentro de un área protegida "podrán aprovechar de manera
sostenible los recursos naturales de acuerdo con sus usos tradicionales, actividades artesanales
ancestrales y para fines de subsistencia", conforme al plan de manejo, la
categoría, la zonificación y las políticas públicas. Basta uno de los tres usos (I-4627). -/
def aprovechamientoComunitario (usoTradicional artesanalAncestral subsistencia
    conformeAlPlanCategoriaYZonificacion sostenible : Bool) : Bool :=
  (usoTradicional || artesanalAncestral || subsistencia) &&
    conformeAlPlanCategoriaYZonificacion && sostenible

structure Solicitante where
  extranjero : Bool
  /-- Ocupación material de buena fe, sin violencia ni clandestinidad. -/
  ocupacionDeBuenaFe : Bool
  /-- Años ininterrumpidos de ocupación antes de la declaratoria. -/
  aniosAntesDeLaDeclaratoria : Nat
  posesionAncestral : Bool
  deriving Repr, DecidableEq

/-- Art. 50, numeral 1: solo ingresan a legalizar quienes han ocupado de buena fe "por un período
ininterrumpido no menor a 5 años antes de la declaratoria de dicha área, o las que se encuentren
en posesión ancestral de conformidad con la ley". El mismo artículo: "Las personas naturales o
jurídicas extranjeras no podrán adquirir a ningún título tierras en las áreas protegidas". -/
def puedeLegalizar (s : Solicitante) : Bool :=
  puedeAdquirirEnAreaProtegida s.extranjero &&
    ((s.ocupacionDeBuenaFe && decide (5 ≤ s.aniosAntesDeLaDeclaratoria)) || s.posesionAncestral)

theorem extranjero_no_legaliza (s : Solicitante) (h : s.extranjero = true) :
    puedeLegalizar s = false := by
  simp [puedeLegalizar, puedeAdquirirEnAreaProtegida, h]

example : puedeLegalizar ⟨false, true, 5, false⟩ = true ∧
    puedeLegalizar ⟨false, true, 4, false⟩ = false ∧
    puedeLegalizar ⟨false, false, 0, true⟩ = true := by decide

/-- Art. 53: la autoridad autoriza obras "de manera excepcional, siempre que se cumplan las
condiciones de no afectar la funcionalidad del área protegida, estar de acuerdo al plan de manejo
y zonificación del área protegida y no contrariar las prohibiciones y restricciones previstas en
la Constitución y en este Código". -/
def obraAutorizable (afectaLaFuncionalidad conformeAlPlan contrariaProhibiciones : Bool) :
    Bool :=
  !afectaLaFuncionalidad && conformeAlPlan && !contrariaProhibiciones

inductive Extraccion where
  | hidrocarburos
  | mineriaNoMetalica
  | forestal
  | mineriaMetalica
  deriving Repr, DecidableEq

/-- Art. 54: "Se prohíben las actividades extractivas de hidrocarburos y minería no metálica
dentro del Sistema Nacional de Áreas Protegidas y en zonas declaradas como intangibles, incluida
la explotación forestal, salvo la excepción prevista en la Constitución" y "Se prohíbe todo tipo
de minería metálica en cualquiera de sus fases en áreas protegidas, centros urbanos y zonas
intangibles." -/
def extraccionAutorizable : Extraccion → Zona → Bool → Bool → Bool
  | .mineriaMetalica, z, p, d => mineriaMetalicaPermitida z p d
  | _, z, p, d => extraccionPermitida z p d

theorem mineria_metalica_sin_excepcion (p d : Bool) :
    extraccionAutorizable .mineriaMetalica .areaProtegida p d = false := rfl

theorem hidrocarburos_solo_con_la_excepcion (p d : Bool) :
    extraccionAutorizable .hidrocarburos .areaProtegida p d = (p && d) := rfl

inductive Reglas where
  | delAreaProtegida
  | delAreaEspecial
  deriving Repr, DecidableEq

/-- Art. 55: si un área especial se estableció antes que un área protegida sobre el mismo
lugar, "prevalecerán las reglas para las áreas protegidas". El caso inverso no lo dice
(I-3803). -/
def reglasDelTraslape (_areaEspecialEsAnterior : Bool) : Reglas := .delAreaProtegida

inductive ProductoDeServidumbre where
  | noMaderableDeSimpleRecoleccion
  | usoNoConsuntivo
  | madera
  | otroConsuntivo
  deriving Repr, DecidableEq

/-- Art. 61: la cobertura de las servidumbres ecológicas "solo puede ser objeto de
aprovechamiento de productos no maderables de simple recolección y de usos no consuntivos". -/
def aprovechableEnServidumbre : ProductoDeServidumbre → Bool
  | .noMaderableDeSimpleRecoleccion | .usoNoConsuntivo => true
  | .madera | .otroConsuntivo => false

structure Servidumbre where
  constituidaPorElPropietario : Bool
  franjaRibereniaOLaderaEscarpada : Bool
  deriving Repr, DecidableEq

/-- Art. 61: "Las servidumbres ecológicas obligatorias son las franjas de protección ribereña de
los cuerpos de agua, así como las laderas escarpadas naturales." Las voluntarias las constituye
el propietario. -/
def hayServidumbre (s : Servidumbre) : Bool :=
  s.constituidaPorElPropietario || s.franjaRibereniaOLaderaEscarpada

theorem la_ribera_no_necesita_voluntad : hayServidumbre ⟨false, true⟩ = true := rfl

/-- Los seis requisitos del Art. 63H, además de los de la UNESCO. -/
structure Candidatura where
  requisitosUnesco : Bool
  provinciasQueAbarca : Nat
  cartaDeResponsabilidadProvincial : Bool
  cartaEntreGobiernos : Bool
  planDeTrabajo : Bool
  planDeAccion : Bool
  planDeCogestion : Bool
  decisionesDeAutoridades : Bool
  deriving Repr, DecidableEq

/-- Art. 63H, numeral 1: "Carta de compromiso y de responsabilidad del gobierno provincialo (sic)
de los gobiernos provinciales, en caso de que el territorio del geoparque propuesto incluya dos o
más provincias". La carta se exige siempre, de uno o de todos los gobiernos (I-3804). -/
def candidaturaCompleta (c : Candidatura) : Bool :=
  c.requisitosUnesco && c.cartaDeResponsabilidadProvincial && c.cartaEntreGobiernos &&
    c.planDeTrabajo && c.planDeAccion && c.planDeCogestion && c.decisionesDeAutoridades

example : candidaturaCompleta ⟨true, 2, true, true, true, true, true, true⟩ = true ∧
    candidaturaCompleta ⟨true, 1, true, true, true, true, false, true⟩ = false := by decide

end LeyesEcuador.CodigoAmbiente
