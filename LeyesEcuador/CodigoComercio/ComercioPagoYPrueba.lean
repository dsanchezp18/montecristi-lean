import LeyesEcuador.Basico

/-!
# Pago, interpretación y prueba (Código de Comercio, Arts. 249 a 269)

Autor: Daniel Sánchez
-/

namespace LeyesEcuador.CodigoComercio.PagoYPrueba

/-- Art. 249: las obligaciones en dinero se satisfacen "en dólares de los Estados Unidos de
América"; las contraídas en moneda extranjera "se cubrirán en la moneda o divisa estipulada". -/
inductive Moneda where
  | dolar
  | extranjera (codigo : Nat)
  deriving Repr, DecidableEq

def monedaDePago (estipulada : Option Moneda) : Moneda := estipulada.getD .dolar

/-- Art. 250: la deuda de dinero se cumple en el domicilio del acreedor al vencimiento; si es
distinto de donde se contrajo "y por ello resultare más oneroso su cumplimiento, el deudor podrá
hacer el pago en su propio domicilio". Art. 250: "sin perjuicio de lo convenido entre las
partes." -/
def puedePagarEnSuDomicilio (pactoDeLugar lugarDistinto masOneroso : Bool) : Bool :=
  !pactoDeLugar && lugarDistinto && masOneroso

/-- Art. 252: la ejecución de contratos celebrados fuera y exigibles en el Ecuador se arregla a
las leyes de la República, "a menos que los contratantes hubieren acordado otra cosa." -/
def rigeLaLeyEcuatoriana (exigibleEnEcuador pactoEnContrario : Bool) : Bool :=
  exigibleEnEcuador && !pactoEnContrario

/-- Art. 255: "Salvo norma legal en contrario, el acreedor no está obligado a aceptar el pago
antes del vencimiento de la obligación." Art. 256: "El acreedor no está obligado a recibir el
cumplimiento parcial de la obligación." -/
def debeRecibir (antesDelVencimiento leyLoPermite parcial : Bool) : Bool :=
  (!antesDelVencimiento || leyLoPermite) && !parcial

theorem el_parcial_se_puede_rechazar (a l : Bool) : debeRecibir a l true = false := by
  simp [debeRecibir]

/-- Art. 260: "El finiquito de
una cuota hará presumir el pago de las cuotas anteriores de la misma carta." Cuotas que se
presumen pagadas con el finiquito de la cuota `n`. -/
def cuotasPresumidasPagadas (n : Nat) : List Nat := List.range' 1 (n - 1)

theorem presume_todas_las_anteriores (n k : Nat) (h : 1 ≤ k) (hk : k < n) :
    k ∈ cuotasPresumidasPagadas n := by
  simp only [cuotasPresumidasPagadas, List.mem_range'_1]
  omega

/-- Art. 258: "El finiquito de una deuda corriente hace presumir el de las anteriores, cuando el
comerciante que lo ha dado arregla sus cuentas por períodos fijos." -/
def cuentasPresumidasPagadas (periodosFijos : Bool) (n : Nat) : List Nat :=
  if periodosFijos then cuotasPresumidasPagadas n else []

/-- Art. 259: "Las cuentas que, sin objetar, hubiere retenido más de seis meses la persona a quien
se pasaren, se reputarán aprobadas." -/
def cuentaAprobada (mesesRetenida : Nat) (objetada : Bool) : Bool :=
  !objetada && decide (6 < mesesRetenida)

example : cuentaAprobada 6 false = false ∧ cuentaAprobada 7 false = true ∧
    cuentaAprobada 12 true = false := by decide

/-- Art. 259: el que paga o da finiquito "no pierde el derecho de solicitar la rectificación de
los errores, omisiones, partidas duplicadas u otros vicios". -/
def puedePedirRectificacion (_pago : Bool) (hayVicio : Bool) : Bool := hayVicio

/-- Art. 262: en el pago por transferencia, "la obligación se cumple al hacerse efectiva la
transferencia a la institución financiera del acreedor." -/
def pagadoPorTransferencia (cuentaDadaAConocer efectiva : Bool) : Bool :=
  cuentaDadaAConocer && efectiva

/-- Art. 264: "En el caso de contratos que se celebren entre un comerciante y quien no lo es, las
dudas se interpretarán a favor de este último." -/
def favorecidoEnLaDuda (unoEsComerciante otroEsComerciante : Bool) : Option Bool :=
  match unoEsComerciante, otroEsComerciante with
  | true, false => some false
  | false, true => some true
  | _, _ => none

/-- Art. 265: se prefiere la versión a la que las partes dieron prevalencia; en su defecto,
"aquella en la cual el contrato hubiera sido redactado originariamente". -/
def versionPreferida (prevalente : Option Nat) (original : Nat) : Nat := prevalente.getD original

/-- Art. 269: cuando la ley exige que el contrato conste por escrito como requisito de forma,
"ninguna otra prueba es admisible; y a falta de este requisito, el contrato se tiene como no
celebrado." Art. 268: la prueba de testigos es admisible "cualquiera que sea el importe",
"salvo los casos en que la Ley disponga expresamente lo contrario." -/
def admiteTestigos (formaEscrita leyLosExcluye : Bool) (_importe : Nat) : Bool :=
  !formaEscrita && !leyLosExcluye

def seTieneComoCelebrado (formaEscrita consta : Bool) : Bool := !formaEscrita || consta

theorem el_importe_no_excluye_testigos (a b : Nat) (f l : Bool) :
    admiteTestigos f l a = admiteTestigos f l b := rfl

end LeyesEcuador.CodigoComercio.PagoYPrueba
