import LeyesEcuador.COGEP.Terminos

/-!
# Estabilidad tributaria, industrias básicas y turismo (COPCI, artículos sin número)

Autor: Daniel Sánchez

Los artículos sin número que siguen a los Arts. 26, 55 y 95: quién puede pactar estabilidad
tributaria, qué cubre, cuándo se pierde, cuáles son las industrias básicas y la exoneración de
las MIPYMES de turismo. Los montos están en centavos.
-/

namespace LeyesEcuador.COPCI

open COGEP (Calendario enTermino semanaHabil)

/-! ## Industrias básicas -/

inductive Sector where
  | mineriaMetalicaMedianaOGran
  | fundicionCobreOAluminio
  | siderurgiaAceroPlano
  | refinacionDeHidrocarburos
  | petroquimica
  | celulosa
  | astilleros
  | otro
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-95-1: son industrias básicas la "Fundición y refinación de cobre y/o
aluminio", la siderúrgica de acero plano, la refinación de hidrocarburos, la petroquímica, la
celulosa y la "Construcción y reparación de embarcaciones navales." -/
def esIndustriaBasica : Sector → Bool
  | .fundicionCobreOAluminio | .siderurgiaAceroPlano | .refinacionDeHidrocarburos
  | .petroquimica | .celulosa | .astilleros => true
  | _ => false

/-! ## Quién puede tener estabilidad tributaria -/

/-- Art. innumerado-tras-26-1: la minería metálica a mediana y gran escala tiene derecho; a otros
sectores, "incluyendo a las industrias básicas", se les puede conceder a petición de parte si "El
monto de la inversión sea mayor a 100 millones de dólares" y hay informe técnico. -/
def puedeTenerEstabilidad (s : Sector) (monto : Nat) (pide informeTecnico : Bool) : Bool :=
  s == .mineriaMetalicaMedianaOGran
    || (pide && decide (usd 100000000 < monto) && informeTecnico)

theorem cien_millones_no_bastan (s : Sector) (p i : Bool)
    (h : s ≠ .mineriaMetalicaMedianaOGran) :
    puedeTenerEstabilidad s (usd 100000000) p i = false := by
  cases s <;> simp_all [puedeTenerEstabilidad]

/-- Art. innumerado-tras-26-2: con estabilidad, la tarifa de la minería a gran y mediana escala,
de las industrias básicas que adopten el incentivo y de las inversiones que cambien la matriz
productiva "será aquella general establecida para sociedades". La general entra como dato. -/
def tarifaConEstabilidad (general : Nat) (s : Sector) (cambiaMatriz : Bool) : Option Nat :=
  if s == .mineriaMetalicaMedianaOGran || esIndustriaBasica s || cambiaMatriz then some general
  else none

/-! ## Alcance y vigencia -/

inductive Impuesto where
  | renta
  | salidaDeDivisas
  | otroDirectoNacional
  | valorAgregado
  | otro
  deriving Repr, DecidableEq

/-- Qué parte de un impuesto queda estable. -/
inductive Extension where
  /-- Base imponible y cuantía. -/
  | baseYCuantia
  | tarifasYExenciones
  | ninguna
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-26-3: en renta cubre "todas las normas que permiten determinar la base
imponible y la cuantía del tributo a pagar"; en salida de divisas y otros directos nacionales, si
se pacta, solo tarifas y exenciones; el IVA, si también se pacta (I-4606), solo para la minería cuya
producción "se destine a la exportación". -/
def alcanceDeEstabilidad (s : Sector) (exporta seExtiende : Bool) : Impuesto → Extension
  | .renta => .baseYCuantia
  | .salidaDeDivisas | .otroDirectoNacional =>
    if seExtiende then .tarifasYExenciones else .ninguna
  | .valorAgregado =>
    if s == .mineriaMetalicaMedianaOGran && exporta && seExtiende then .tarifasYExenciones
    else .ninguna
  | .otro => .ninguna

/-- Art. innumerado-tras-26-3, letra a): no se estabilizan las "normas referentes a facultades,
procedimientos, métodos y deberes formales". -/
def normaEstabilizable (esDeFacultadesODeberesFormales : Bool) : Bool :=
  !esDeFacultadesODeberesFormales

/-- Art. innumerado-tras-26-4: "El plazo de vigencia de la estabilidad tributaria será como
máximo, el plazo del contrato de inversión suscrito". -/
def vigenciaDeEstabilidad (pactada plazoDelContrato : Nat) : Nat := min pactada plazoDelContrato

theorem estabilidad_no_dura_mas_que_el_contrato (p c : Nat) : vigenciaDeEstabilidad p c ≤ c :=
  Nat.min_le_right _ _

/-! ## Pérdida del incentivo -/

/-- Art. innumerado-tras-26-5: ante un incumplimiento sin causa justificada se notifica y se
concede "el término de 15 días para que presente las justificaciones"; si no se desvirtúan los
hechos, se pierde la estabilidad. -/
def pierdeEstabilidad (cal : Calendario) (incumple : Bool) (notificacion hoy : Nat)
    (desvirtuado : Bool) : Bool :=
  incumple && !desvirtuado && decide (notificacion < hoy) && !enTermino cal 15 notificacion hoy

example : pierdeEstabilidad (semanaHabil []) true 0 21 false = false ∧
    pierdeEstabilidad (semanaHabil []) true 0 22 false = true := by decide

/-- Art. innumerado-tras-26-5: "el inversor no podrá renunciar al beneficio, el cual solo podrá
darse por terminado por las causales previstas legalmente." -/
def terminaLaEstabilidad (_renuncia causalLegal : Bool) : Bool := causalLegal

theorem renunciar_no_termina (r : Bool) : terminaLaEstabilidad r false = false := rfl

/-! ## MIPYMES de turismo -/

/-- Art. innumerado-tras-55-1: los emprendimientos turísticos de micro, pequeñas y medianas
empresas, comunitarios o asociativos, "tendrán una exoneración de impuesto a la renta por 20
años." El artículo no pide monto mínimo; choca con las reglas de turismo de la LRTI (I-3606).
Tampoco se exige inversión nueva, que solo está en el epígrafe (I-4607). -/
def aniosDeExoneracionTuristica (turistico mipymeComunitarioOAsociativo : Bool) : Nat :=
  if turistico && mipymeComunitarioOAsociativo then 20 else 0

end LeyesEcuador.COPCI
