import LeyesEcuador.COGEP.Terminos

/-!
# Decomiso, reclamos, exenciones y depósito (COPCI, Arts. 123 a 127 y 135)

Autor: Daniel Sánchez

Los montos están en centavos. Los términos se cuentan en días hábiles (I-601) y los plazos en días
de calendario.
-/

namespace LeyesEcuador.COPCI

open COGEP (Calendario enTermino enPlazo semanaHabil)

/-! ## Art. 123: decomiso administrativo -/

inductive CausaDeDecomiso where
  | rezagadaSinDueno
  | naufraga
  | robadaRecuperadaSinDueno
  | noReembarcada
  /-- Medio de transporte aprehendido; días desde la notificación al Estado de procedencia. -/
  | medioDeTransporte (dias : Nat) (reclamado : Bool)
  deriving Repr, DecidableEq

/-- Art. 123: se decomisan, entre otras, las "Mercancías náufragas" y el medio de transporte no
reclamado "dentro del plazo de noventa (90) días contados a partir de la notificación." -/
def procedeDecomiso : CausaDeDecomiso → Bool
  | .medioDeTransporte dias reclamado => !reclamado && decide (90 < dias)
  | _ => true

/-- Art. 123, letra d): en la mercancía no reembarcada "no se extingue la obligación de pagar las
tasas por servicios aduaneros". -/
def deudaTrasDecomiso (c : CausaDeDecomiso) (tasas : Nat) : Nat :=
  match c with
  | .noReembarcada => tasas
  | _ => 0

/-! ## Art. 124: reclamos y recursos -/

/-- Art. 124: el reclamo se presenta "dentro del término de" veinte días desde la notificación. -/
def reclamoOportuno (cal : Calendario) (notificacion presentacion : Nat) : Bool :=
  enTermino cal 20 notificacion presentacion

/-- Art. 124: el reclamo se resuelve "dentro del plazo de noventa (90) días" y el recurso de
revisión "dentro del plazo de ciento veinte (120) días". -/
def resolucionEnPlazo (esRevision : Bool) (presentacion resolucion : Nat) : Bool :=
  enPlazo (if esRevision then 120 else 90) presentacion resolucion

/-- Notificado un lunes (día 0): vence el lunes de la quinta semana (día 28). -/
example : reclamoOportuno (semanaHabil []) 0 28 = true ∧
    reclamoOportuno (semanaHabil []) 0 29 = false := by decide

/-! ## Art. 125: exenciones -/

/-- Las letras del Art. 125. La segunda "n)" es la de actividades culturales. -/
inductive Letra where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | nCultural | o
  deriving Repr, DecidableEq

/-- Art. 125: las exenciones las concede la dirección distrital, "excepto las de las letras a), b),
c), d), f), g), j), k) y l); en cuyos casos no se requerirá resolución administrativa". -/
def requiereResolucion : Letra → Bool
  | .a | .b | .c | .d | .f | .g | .j | .k | .l => false
  | _ => true

/-- Art. 125: la exención cubre los tributos al comercio exterior, "excepto las tasas por servicios
aduaneros". Lo que se paga. -/
def pagoConExencion (_tributos tasas : Nat) : Nat := tasas

/-- Art. 125, letra o): el incentivo de los contratos de inversión "aplica únicamente para los
tributos establecidos en el literal a) del artículo 108 de este Código", los arancelarios, "hasta
por los montos y plazos establecidos" en el contrato y "siempre que dichas adquisiciones sean
necesarias para el desarrollo del proyecto." -/
def exencionPorContrato (enPlazoDelContrato necesaria : Bool) (arancel cupoDisponible : Nat) :
    Nat :=
  if enPlazoDelContrato && necesaria then min arancel cupoDisponible else 0

/-- Art. 125, letra d): el sector público y las sociedades cuyo capital sea público "al menos en el
50%" están exentos, igual que "la Junta de Beneficencia de Guayaquil y la Sociedad de Lucha Contra
el Cáncer (SOLCA)", sin mirar su capital; las de economía mixta, "en el porcentaje que corresponda a
la participación del sector público". Las dos reglas se cruzan para las mixtas (I-3622): aquí la
mixta se exonera en proporción. -/
def porcientoExento (nombradaPorLaLey economiaMixta : Bool) (participacionPublica : Nat) : Nat :=
  if nombradaPorLaLey then 100
  else if economiaMixta then participacionPublica
  else if 50 ≤ participacionPublica then 100 else 0

/-- Art. 125, letra e): "No habrá exención de impuestos en las donaciones de vehículos, excepto
cuando se trate de aquellos necesarios para usos especiales" compatibles con la actividad del
beneficiario. -/
def donacionDeVehiculoExenta (usoEspecial compatible : Bool) : Bool := usoEspecial && compatible

/-! ## Art. 126: reimportación y devolución -/

/-- Art. 126: la reimportación en el mismo estado está exenta salvo tasas, pero si hubo devolución
de valores, como en el drawback, "se deberá verificar primero el reintegro total de esos valores". -/
def reimportacionExenta (mismoEstado : Bool) (devuelto reintegrado : Nat) : Bool :=
  mismoEstado && decide (devuelto ≤ reintegrado)

/-! ## Art. 127: transferencia de dominio -/

/-- Art. 127: libre "luego de transcurridos cinco años"; antes, "previo el pago de las alícuotas
mensuales, tomando en cuenta la parte proporcional que falte para completar dicho plazo"; libre si
el adquirente "gocen del mismo beneficio". `meses` son los meses cumplidos. -/
def pagoPorTransferir (exonerado meses : Nat) (adquirenteConElMismoBeneficio : Bool) : Nat :=
  if adquirenteConElMismoBeneficio then 0 else exonerado * (60 - meses) / 60

theorem a_los_cinco_anos_no_se_paga (e m : Nat) (b : Bool) (h : 60 ≤ m) :
    pagoPorTransferir e m b = 0 := by
  have : 60 - m = 0 := by omega
  cases b <;> simp [pagoPorTransferir, this]

theorem nunca_mas_que_lo_exonerado (e m : Nat) (b : Bool) : pagoPorTransferir e m b ≤ e := by
  cases b
  · simp only [pagoPorTransferir, Bool.false_eq_true, ite_false]
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm 60]
      exact Nat.mul_le_mul_left e (Nat.sub_le 60 m))
  · simp [pagoPorTransferir]

example : pagoPorTransferir (usd 6000) 24 false = usd 3600 := by decide

/-! ## Art. 135: quién responde en el depósito -/

/-- Art. 135, letra a): la bodega autorizada debe "Indemnizar al dueño o consignatario de la carga"
y "Pagar al Estado los tributos correspondientes", también los de mercancías robadas o
siniestradas en el traslado hasta las bodegas. -/
def bodegaPaga (perdida tributos danoAlDueno : Nat) : Nat :=
  if perdida == 0 then 0 else tributos + danoAlDueno

/-- Art. 135, letra b): el dueño o consignante indemniza los daños en las bodegas "cuando no
hubiere manifestado estas condiciones en los documentos de embarque, o informado expresamente de
ellas". -/
def duenoResponde (manifestado informado : Bool) (dano : Nat) : Nat :=
  if !manifestado && !informado then dano else 0

end LeyesEcuador.COPCI
