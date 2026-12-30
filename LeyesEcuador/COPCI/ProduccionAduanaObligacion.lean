import LeyesEcuador.COGEP.Terminos

/-!
# La obligación aduanera (COPCI, Arts. 108 a 114, 116, 119 a 122 y 132)

Autor: Daniel Sánchez

Los montos están en centavos. Los días se numeran como en el calendario del COGEP; los días
hábiles para pagar se cuentan con sus términos (I-601).
-/

namespace LeyesEcuador.COPCI

open COGEP (Calendario enTermino semanaHabil Fecha)

/-! ## Art. 108: qué es tributo -/

/-- Art. 108: los tributos son "Los derechos arancelarios", los impuestos ligados al ingreso o
salida y "Las tasas por servicios aduaneros." Los recargos por defensa comercial "no podrán ser
considerados como tributos". -/
def tributos (arancel impuestos tasas : Nat) : Nat := arancel + impuestos + tasas

/-- Total que se paga: los tributos y, aparte, los recargos. -/
def totalAPagar (arancel impuestos tasas recargos : Nat) : Nat :=
  tributos arancel impuestos tasas + recargos

/-! ## Arts. 109 y 132: cuándo nace -/

/-- Art. 109: la obligación "nace con el ingreso de mercancías al territorio aduanero, o con la
salida de mercancías". Art. 132: el ingreso o salida de unidades de carga "no dará lugar al
nacimiento de la obligación tributaria aduanera", salvo que se declaren a un régimen para otro
uso. -/
def naceObligacion (cruzaLaFrontera esUnidadDeCarga paraOtroFin : Bool) : Bool :=
  cruzaLaFrontera && (!esUnidadDeCarga || paraOtroFin)

/-! ## Art. 110: base imponible -/

/-- Art. 110: la base de los derechos arancelarios es "el valor en aduana de las mercancías
importadas, incluido el flete." El seguro no se nombra; queda dentro solo si la valoración lo pone
en el valor en aduana (I-3619). -/
def baseImponible (valorDeTransaccion flete : Nat) : Nat := valorDeTransaccion + flete

/-! ## Art. 111: contribuyente -/

inductive Operacion where
  | importacion
  | exportacion
  deriving Repr, DecidableEq

inductive ContribuyenteAduanero where
  | propietarioOConsignatario
  | consignante
  deriving Repr, DecidableEq

/-- Art. 111: "En las importaciones, contribuyente es el propietario o consignatario de las
mercancías; y, en las exportaciones, contribuyente es el consignante." -/
def contribuyente : Operacion → ContribuyenteAduanero
  | .importacion => .propietarioOConsignatario
  | .exportacion => .consignante

/-! ## Art. 112: qué norma y qué tributos se aplican -/

structure FechasDeDespacho where
  embarque : Nat
  ingresoAZonaPrimaria : Nat
  aceptacionDeDeclaracion : Nat
  deriving Repr, DecidableEq

/-- Art. 112: "Los tributos aplicables son los vigentes a la fecha de aceptación de la declaración
aduanera a consumo de las mercancías en la importación; y, en la exportación, serán los vigentes a
la fecha de ingreso a la zona primaria aduanera." -/
def fechaDeTributos (o : Operacion) (f : FechasDeDespacho) : Nat :=
  match o with
  | .importacion => f.aceptacionDeDeclaracion
  | .exportacion => f.ingresoAZonaPrimaria

/-- Art. 112: los documentos de acompañamiento de la importación se rigen por la norma "vigente a
la fecha de embarque de las mercancías". -/
def fechaDeDocumentos (o : Operacion) (f : FechasDeDespacho) : Nat :=
  match o with
  | .importacion => f.embarque
  | .exportacion => f.aceptacionDeDeclaracion

/-! ## Arts. 113 y 116: exigibilidad, pago e intereses -/

inductive OrigenDeLaDeuda where
  | declaracion (autorizacionDePago : Nat)
  | tasa (autorizacionDePago : Nat)
  | otroActo (diaHabilSiguienteALaNotificacion firmeza notificacion : Nat) (controlPosterior : Bool)
  deriving Repr, DecidableEq

/-- Art. 113: en la declaración y en las tasas, exigible "desde el día en que se autoriza el pago";
en lo demás, "desde el día hábil siguiente al de la notificación". -/
def exigibleDesde : OrigenDeLaDeuda → Nat
  | .declaracion d => d
  | .tasa d => d
  | .otroActo h _ _ _ => h

/-- Art. 116: en la declaración y las tasas se paga "dentro de los dos (2) días hábiles siguientes";
en lo demás, cuando el acto "adquiera firmeza". La firmeza se toma como último día (I-4604). -/
def pagoEnPlazo (cal : Calendario) (o : OrigenDeLaDeuda) (pago : Nat) : Bool :=
  match o with
  | .declaracion d => enTermino cal 2 d pago
  | .tasa d => enTermino cal 2 d pago
  | .otroActo _ firmeza _ _ => decide (pago ≤ firmeza)

/-- Art. 116: los intereses corren "desde la fecha de exigibilidad de la obligación aduanera"; en
control posterior, "desde la fecha de notificación del acto de determinación de control
posterior". -/
def interesesDesde : OrigenDeLaDeuda → Nat
  | .otroActo _ _ notificacion true => notificacion
  | o => exigibleDesde o

/-- Autorizado el viernes (día 4), se puede pagar hasta el martes (día 8). -/
example : pagoEnPlazo (semanaHabil []) (.declaracion 4) 8 = true ∧
    pagoEnPlazo (semanaHabil []) (.declaracion 4) 9 = false := by decide

/-! ## Arts. 114, 119, 121 y 122: extinción -/

/-- Art. 119: se compensan las deudas aduaneras en firme con créditos tributarios reconocidos,
"siempre que dichos créditos no se hallen prescritos". Es el monto que se compensa. -/
def compensable (deudaFirme reconocido prescrito : Bool) (deuda credito : Nat) : Nat :=
  if deudaFirme && reconocido && !prescrito then min deuda credito else 0

theorem compensacion_no_pasa (f r p : Bool) (d c : Nat) :
    compensable f r p d c ≤ d ∧ compensable f r p d c ≤ c := by
  unfold compensable
  split <;> omega

/-- Art. 121: el abandono expreso es la renuncia escrita y "no procede cuando se haya configurado
respecto de las mercancías presunción fundada de delito o abandono tácito." -/
def abandonoExpresoProcede (escrito facultado presuncionDeDelito abandonoTacito : Bool) : Bool :=
  escrito && facultado && !presuncionDeDelito && !abandonoTacito

inductive Momento where
  | antesDelArribo
  | depositoTemporal
  | perfeccionamientoActivo
  | otro
  deriving Repr, DecidableEq

inductive Siniestro where
  | casoFortuitoOFuerzaMayor
  | sustraccionHurtoORobo
  | otro
  deriving Repr, DecidableEq

/-- Art. 122: la pérdida o destrucción total extingue la obligación antes del arribo, en depósito
temporal o en perfeccionamiento activo, por "caso fortuito o fuerza mayor, aceptado por la
Administración Aduanera"; no la extingue "la sustracción, el hurto o el robo de las mercancías
producido dentro del territorio nacional." -/
def extinguePorPerdida (m : Momento) (s : Siniestro) (aceptado total : Bool) : Bool :=
  m != .otro && s == .casoFortuitoOFuerzaMayor && aceptado && total

theorem el_robo_no_extingue (m : Momento) (a t : Bool) :
    extinguePorPerdida m .sustraccionHurtoORobo a t = false := by
  cases m <;> rfl

/-- Art. 114: "La obligación tributaria aduanera se extingue por".
Art. 114: se extingue por "Pago", compensación, prescripción, abandono expreso o definitivo,
pérdida total o decomiso. La compensación y el pago parciales dejan saldo (I-3620). -/
def saldo (obligacion pagado compensado : Nat) : Nat := obligacion - pagado - compensado

/-! ## Art. 120: prescripción -/

/-- Art. 120: la acción de cobro "prescribe en el plazo de cinco años contados desde la fecha en que
fueron exigibles." y la interrupción reinicia la cuenta desde la notificación (I-3621), si llega
"antes del vencimiento del plazo de prescripción señalado." Las fechas usan el calendario civil. -/
def vencimientoDePrescripcion (exigible : Fecha) (interrupcion : Option Fecha) : Fecha :=
  let limite := COGEP.ultimoDiaDelPlazo exigible 60
  match interrupcion with
  | some i => if i.noDespuesDe limite then COGEP.ultimoDiaDelPlazo i 60 else limite
  | none => limite

/-- Art. 120: "La prescripción en materia aduanera debe ser alegada expresamente" y no se declara
de oficio. -/
def seDeclaraPrescrita (transcurrioElPlazo alegada : Bool) : Bool := transcurrioElPlazo && alegada

theorem sin_alegarla_no_hay_prescripcion (t : Bool) : seDeclaraPrescrita t false = false := by
  simp [seDeclaraPrescrita]

/-- Art. 120: el reclamo de pago indebido "prescribe en cinco años contados desde la fecha en que se
verificó el pago". -/
def limiteParaReclamarPago (pago : Fecha) : Fecha := COGEP.ultimoDiaDelPlazo pago 60

example : vencimientoDePrescripcion ⟨2026, 3, 1⟩ none = ⟨2031, 3, 1⟩ := by decide

/-- Notificar después de vencido el plazo no lo revive. -/
example : vencimientoDePrescripcion ⟨2020, 3, 1⟩ (some ⟨2026, 1, 10⟩) = ⟨2025, 3, 1⟩ ∧
    vencimientoDePrescripcion ⟨2020, 3, 1⟩ (some ⟨2024, 1, 10⟩) = ⟨2029, 1, 10⟩ := by decide

end LeyesEcuador.COPCI
