import LeyesEcuador.RegimenTributario.ResidenciaYBeneficios

/-!
# Zonas francas: tributos y ventas (COPCI, Arts. 50.3, 50.4, 50.6, 50.13, 50.17, 50.19 y 125.1)

Autor: Daniel Sánchez

Los montos están en centavos. Los años se cuentan desde la declaratoria, empezando en 0 (I-3610).
-/

namespace LeyesEcuador.COPCI

/-! ## Art. 50.3: impuesto a la renta y exoneraciones -/

/-- Art. 50.3: "tarifa de cero por ciento (0%) de Impuesto a la Renta por los cinco (5) primeros
años de declaratoria desde el primer año" y luego "una tasa fija del quince por ciento (15%)". -/
def tarifaDeRentaZonaFranca (anio : Nat) : Nat := if anio < 5 then 0 else 15

/-- El Art. 50.3 da las mismas tarifas que el artículo sin número que sigue al 9 de la LRTI. Lo
que cambia es desde cuándo se cuenta (I-3610). -/
theorem igual_a_la_lrti (anio : Nat) :
    tarifaDeRentaZonaFranca anio = RegimenTributario.tarifaZonaFranca anio := rfl

def impuestoALaRenta (anio base : Nat) : Nat := porcentaje (tarifaDeRentaZonaFranca anio) base

example : impuestoALaRenta 4 (usd 1000) = 0 ∧ impuestoALaRenta 5 (usd 1000) = usd 150 := by decide

inductive Tributo where
  | valorAgregado
  | salidaDeDivisas
  | comercioExterior
  | creadoDespues
  | provincialOMunicipal
  deriving Repr, DecidableEq

/-- Art. 50.3: "se exonera del impuesto al valor agregado, impuesto a salida de divisas, todos los
tributos al comercio exterior y cualquier otro que se creare, así requiera de exoneración expresa.";
los provinciales y municipales pueden "ser exonerado por sus autoridades competentes". -/
def exonerado : Tributo → Bool → Bool
  | .provincialOMunicipal, decisionLocal => decisionLocal
  | _, _ => true

/-! ## Arts. 50.4 y 50.17: compras en el territorio nacional -/

inductive Compra where
  | materiaPrima
  | insumo
  | bien
  | materialDeConstruccion
  | servicio
  deriving Repr, DecidableEq

/-- Art. 50.4: hay "devolución IVA" en las compras de "materias primas, insumos, bienes y
materiales de construcción" a proveedores del territorio nacional. Devolución del IVA pagado. -/
def devolucionDeIva (c : Compra) (ivaPagado : Nat) : Nat :=
  match c with
  | .servicio => 0
  | _ => ivaPagado

/-- Art. 50.17: las mercancías enviadas a la zona, "incluyendo materiales de construcción", son
exportación, pero no las "que no sean utilizadas por los usuarios dentro de sus procesos de
producción, transformación y/o elaboración de bienes." Los materiales de construcción se tratan
como exportados por la mención expresa (I-3611). -/
def seConsideraExportacion (materialDeConstruccion usadaEnProduccion : Bool) : Bool :=
  materialDeConstruccion || usadaEnProduccion

/-! ## Art. 50.6: dividendos -/

/-- Art. 50.6: los dividendos de las acciones de operadores y usuarios "están exentos para el pago
del Impuesto a la Renta de los accionistas". -/
def impuestoSobreDividendo (deZonaFranca : Bool) (impuestoOrdinario : Nat) : Nat :=
  if deZonaFranca then 0 else impuestoOrdinario

/-! ## Arts. 125.1 y 50.13: comercio exterior -/

/-- Art. 125.1: están exentas las importaciones de "insumos, bienes de capital y materias primas"
de operadores y usuarios, "siempre que tales bienes sean destinados exclusivamente a la zona
autorizada o utilizados en algunos de los procesos productivos". -/
def importacionExenta (esInsumoCapitalOMateriaPrima soloParaLaZona usadaEnProduccion : Bool) :
    Bool :=
  esInsumoCapitalOMateriaPrima && (soloParaLaZona || usadaEnProduccion)

/-- Art. 50.13: el usuario operador responde solidariamente "por los derechos de importación de la
mercancía que ingrese a la Zona Franca o que salga de ésta sin control". La frase "sin control"
se aplica a la entrada y a la salida (I-3612). -/
def operadorResponde (sinControl : Bool) (derechos : Nat) : Nat :=
  if sinControl then derechos else 0

/-! ## Art. 50.19: venta al territorio nacional -/

/-- Art. 50.19: "El usuario podrá vender hasta el veinte por ciento (20%) de los bienes y servicios
que se produzcan en la Zona Franca al territorio nacional". Se mide en valor (I-3613). -/
def ventaNacionalPermitida (produccion vendida : Nat) : Bool :=
  decide (100 * vendida ≤ 20 * produccion)

theorem venta_no_pasa_de_la_quinta_parte (p v : Nat) (h : ventaNacionalPermitida p v = true) :
    5 * v ≤ p := by
  simp only [ventaNacionalPermitida, decide_eq_true_eq] at h
  omega

example : ventaNacionalPermitida (usd 1000) (usd 200) = true ∧
    ventaNacionalPermitida (usd 1000) (usd 201) = false := by decide

end LeyesEcuador.COPCI
