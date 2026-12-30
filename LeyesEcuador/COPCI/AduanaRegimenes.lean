import LeyesEcuador.Basico

/-!
# Regímenes aduaneros de importación, exportación y devolución (COPCI, Arts. 147 a 160, 169 a 172)

Autor: Daniel Sánchez

Qué pasa con los tributos en cada régimen, las condiciones para no perder el beneficio, la
devolución de tributos, los almacenes libres, el cambio de régimen y lo que ningún régimen libera.
Los plazos y porcentajes que los artículos dejan al reglamento entran como dato.
-/

namespace LeyesEcuador.COPCI

/-! ## Arts. 147 a 153 y 160: qué pasa con los tributos -/

inductive RegimenDeImportacion where
  | paraElConsumo
  | admisionTemporalMismoEstado
  | perfeccionamientoActivo
  | reposicionConFranquicia
  | transformacionBajoControl
  | depositoAduanero
  | reimportacionMismoEstado
  | feriaExhibicion
  | feriaDegustacion
  deriving Repr, DecidableEq

inductive Tributos where
  | sePagan
  | suspendidos
  | exonerados
  deriving Repr, DecidableEq

/-- Art. 147: la mercancía para el consumo circula libremente "luego del pago de los derechos e
impuestos a la importación, recargos y sanciones, cuando hubiere lugar a ellos". Art. 148: la
admisión temporal va "con suspensión total o parcial del pago". Art. 149: el perfeccionamiento
activo, "con suspensión del pago de los derechos e impuestos a la importación y recargos
aplicables". Art. 150: la reposición, "con exoneración de los derechos e impuestos a la
importación y recargos con excepción de las tasas aplicables". Art. 151: la transformación,
con suspensión. Art. 152: el depósito almacena "sin el pago de los derechos e impuestos y
recargos aplicables" mientras dure, que el modelo lee como suspensión (I-3701). Art. 153: la
reimportación, "con exoneración". Art. 160: la feria admite mercancías "con suspensión del pago
de tributos" para exhibición y "libre del pago de tributos al comercio exterior" las de
degustación, promoción y decoración. -/
def tributosDe : RegimenDeImportacion → Tributos
  | .paraElConsumo => .sePagan
  | .admisionTemporalMismoEstado => .suspendidos
  | .perfeccionamientoActivo => .suspendidos
  | .reposicionConFranquicia => .exonerados
  | .transformacionBajoControl => .suspendidos
  | .depositoAduanero => .suspendidos
  | .reimportacionMismoEstado => .exonerados
  | .feriaExhibicion => .suspendidos
  | .feriaDegustacion => .exonerados

/-- Solo el consumo paga todo al entrar. La suspensión parcial del Art. 148 se mide en
`pagoAlIngresar`. -/
theorem solo_consumo_paga (r : RegimenDeImportacion) :
    tributosDe r = .sePagan ↔ r = .paraElConsumo := by
  cases r <;> simp [tributosDe]

/-- Art. 148: la mercancía debe ser reexportada "en un plazo determinado sin experimentar
modificación alguna", salvo la depreciación por el uso. Art. 155 pide lo mismo a la que sale
para reimportarse: "sin haber experimentado modificación alguna, con excepción del deterioro
normal por el uso". El plazo lo fija el reglamento. -/
def cumpleRegimenMismoEstado (plazoDias diaDeRetorno : Nat) (modificada : Bool) : Bool :=
  decide (diaDeRetorno ≤ plazoDias) && !modificada

/-- Art. 149: el cambio de productos compensadores a consumo paga "tributos sobre el componente
importado de dicho producto compensador". -/
def tributosDelCompensador (tarifa : Nat) (componenteImportado _componenteNacional : Centavos) :
    Centavos :=
  porcentaje tarifa componenteImportado

/-- El componente nacional no cambia lo que se paga. -/
theorem componente_nacional_no_tributa (t : Nat) (i n m : Centavos) :
    tributosDelCompensador t i n = tributosDelCompensador t i m := rfl

/-- Art. 150: la franquicia cubre derechos, impuestos y recargos, no las tasas; la mercancía debe
ser "idénticas o similares por su especie, calidad y sus características técnicas" a la nacional
o nacionalizada usada en lo exportado. Lo que paga la reposición. -/
def pagoEnReposicion (identicaOSimilar : Bool) (derechos tasas : Centavos) : Centavos :=
  if identicaOSimilar then tasas else derechos + tasas

/-- Art. 151: el producto transformado paga los derechos "que les correspondan con arreglo a la
naturaleza arancelaria del producto terminado", no la de los insumos. -/
def tributosTransformacion (_tarifaInsumo tarifaProducto : Nat) (valor : Centavos) : Centavos :=
  porcentaje tarifaProducto valor

/-- Art. 153: se reimporta sin tributos "a condición que no hayan sido sometidas a ninguna
transformación, elaboración o reparación en el extranjero" y que todo reembolso, devolución o
subvención concedido al exportar se haya pagado. -/
def reimportacionExonerada (transformadaOReparada beneficiosRestituidos : Bool) : Bool :=
  !transformadaOReparada && beneficiosRestituidos

/-! ## Arts. 156, 157 y 157.1: exportar con exención o devolución -/

/-- Art. 156: la mercancía exportada temporalmente para su "transformación, elaboración o
reparación" vuelve como productos compensadores "con la exención de los tributos
correspondientes conforme las condiciones previstas en el reglamento". -/
def reimportacionDeCompensadorExenta (salioParaPerfeccionamiento cumpleReglamento : Bool) : Bool :=
  salioParaPerfeccionamiento && cumpleReglamento

/-- Los tres casos del Art. 157. -/
inductive UsoEnLaExportacion where
  | transformacion
  | incorporada
  | envaseOAcondicionamiento
  | otro
  deriving Repr, DecidableEq

/-- Art. 157: se devuelven "total o parcial" los tributos pagados por importar mercancías que se
exporten "dentro de los plazos y porcentajes que señale el reglamento": las transformadas, las
incorporadas y los envases. El porcentaje nunca pasa de cien. -/
def devolucionCondicionada (uso : UsoEnLaExportacion) (enPlazo : Bool) (porcentajeReglamento : Nat)
    (pagado : Centavos) : Centavos :=
  if uso ≠ .otro ∧ enPlazo then porcentaje (min porcentajeReglamento 100) pagado else 0

theorem devolucion_no_pasa_de_lo_pagado (u : UsoEnLaExportacion) (e : Bool) (p : Nat)
    (x : Centavos) : devolucionCondicionada u e p x ≤ x := by
  unfold devolucionCondicionada porcentaje
  split
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 100]
    exact Nat.mul_le_mul_left x (Nat.min_le_right _ _)
  · exact Nat.zero_le _

inductive Devolucion where
  | ninguna
  | condicionada
  | simplificada
  deriving Repr, DecidableEq

/-- Art. 157.1: "Los exportadores que se acojan a la devolución simplificada unificada no podrán
acogerse al mismo tiempo a la devolución condicionada". Se elige una. -/
def puedeAcumular (a b : Devolucion) : Bool :=
  !(a == .condicionada && b == .simplificada) && !(a == .simplificada && b == .condicionada)

/-- Art. 157.1: la devolución es "por un porcentaje del valor FOB de exportación", que fija el
Presidente por decreto, y excluye el IVA. Se entrega en notas de crédito. -/
def notaDeCreditoSimplificada (porcentajeDecreto : Nat) (valorFOB : Centavos) : Centavos :=
  porcentaje porcentajeDecreto valorFOB

/-! ## Arts. 158 y 159: almacenes libres y especiales -/

inductive Persona where
  | pasajeroQueSale
  | pasajeroQueIngresa
  | pasajeroEnTransito
  | noPasajero
  deriving Repr, DecidableEq

/-- Art. 158: el almacén libre vende "a pasajeros que salgan del país o que ingresen del
extranjero, en puertos y aeropuertos internacionales, sin el pago de tributos al comercio
exterior". El Art. 198, numeral 3, permite vender además a los pasajeros en tránsito, y así se
lee aquí (I-3702). -/
def puedeVenderAlmacenLibre : Persona → Bool
  | .noPasajero => false
  | _ => true

inductive UsoDelRepuesto where
  | naveAeronaveOUnidadDeCargaDeServicioPublico
  | otro
  deriving Repr, DecidableEq

/-- Art. 159: a los almacenes especiales entran "libre de todo tributo al comercio exterior,
repuestos y piezas de recambio" para naves, aeronaves y unidades de carga del servicio público de
transporte. -/
def repuestoLibreDeTributos : UsoDelRepuesto → Bool
  | .naveAeronaveOUnidadDeCargaDeServicioPublico => true
  | .otro => false

/-! ## Arts. 169 a 172: normas comunes -/

/-- El régimen en que está declarada la mercancía. -/
inductive Declarada where
  | aConsumo
  | suspensivoOLiberatorio
  deriving Repr, DecidableEq

/-- Art. 169: pueden pasar a otro régimen "antes del vencimiento del plazo concedido", cumpliendo
los requisitos. "Prohíbase el cambio de régimen de mercancías declaradas a consumo a cualquier
otro régimen." -/
def puedeCambiarDeRegimen (d : Declarada) (hoy vencimiento : Nat) (cumpleRequisitos : Bool) :
    Bool :=
  d == .suspensivoOLiberatorio && decide (hoy < vencimiento) && cumpleRequisitos

theorem consumo_no_cambia (hoy v : Nat) (r : Bool) :
    puedeCambiarDeRegimen .aConsumo hoy v r = false := rfl

/-- Art. 170: en el cambio a consumo se paga sobre el valor en aduana "aplicando las tarifas y el
tipo de cambio vigentes a la fecha de aceptación de la declaración a consumo". La tarifa es una
función del día. -/
def tributosAlCambiarAConsumo (tarifaDelDia : Nat → Nat) (aceptacionAConsumo : Nat)
    (valorEnAduana : Centavos) : Centavos :=
  porcentaje (tarifaDelDia aceptacionAConsumo) valorEnAduana

/-- Art. 171: "Ninguno de los regímenes especiales libera, compensa ni suspende el pago de las
tasas por servicios, asimismo tampoco permite su devolución." Art. 148: en la
admisión temporal en el mismo estado la suspensión puede ser parcial, y se paga lo no suspendido. Lo
que se paga al entrar, según el régimen. -/
def pagoAlIngresar (r : RegimenDeImportacion) (tributos noSuspendido tasas : Nat) : Nat :=
  match r with
  | .paraElConsumo => tributos + tasas
  | .admisionTemporalMismoEstado => min noSuspendido tributos + tasas
  | _ => tasas

theorem tasas_siempre (r : RegimenDeImportacion) (t n s : Nat) :
    s ≤ pagoAlIngresar r t n s := by
  unfold pagoAlIngresar
  split <;> omega

/-- Art. 147: lo importado para el consumo circula libremente; si entró con exención, rige además el
Art. 127. Art. 172: las mercancías en admisión temporal para perfeccionamiento activo "pueden ser
objeto de transferencia de dominio a favor de terceros, con autorización previa de la
administración aduanera". -/
def puedeTransferirse (r : RegimenDeImportacion) (autorizacionPrevia : Bool) : Bool :=
  r == .paraElConsumo || (r == .perfeccionamientoActivo && autorizacionPrevia)

end LeyesEcuador.COPCI
