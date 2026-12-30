import LeyesEcuador.COGEP.Terminos

/-!
# Abandono y control aduanero (COPCI, Arts. 142 a 144)

Autor: Daniel Sánchez

Los términos y días hábiles se cuentan como en el COGEP (I-601). Los montos están en centavos.
-/

namespace LeyesEcuador.COPCI

open COGEP (Calendario enTermino semanaHabil)

/-! ## Art. 142: abandono tácito -/

/-- Art. 142, letra b): abandono tácito por "Falta de pago de tributos al comercio exterior dentro
del término de veinte días desde que sean" exigibles, "excepto cuando se hayan concedido
facilidades de pago". -/
def abandonoPorFaltaDePago (cal : Calendario) (exigible hoy : Nat) (pagado facilidades : Bool) :
    Bool :=
  !pagado && !facilidades && decide (exigible < hoy) && !enTermino cal 20 exigible hoy

/-- Art. 142: se puede subsanar "dentro de un plazo de veinticinco días hábiles", con multa por
falta reglamentaria. -/
def abandonoSubsanado (cal : Calendario) (configurado subsanacion : Nat) : Bool :=
  enTermino cal 25 configurado subsanacion

/-- Exigible un lunes (día 0): el abandono opera pasado el lunes de la quinta semana. -/
example : abandonoPorFaltaDePago (semanaHabil []) 0 28 false false = false ∧
    abandonoPorFaltaDePago (semanaHabil []) 0 29 false false = true := by decide

/-! ## Art. 143: abandono definitivo -/

/-- Art. 143, letra a): si "dentro de los veinticinco días hábiles contemplados en el artículo
anterior no se subsanan las causales de abandono tácito". -/
def definitivoPorNoSubsanar (cal : Calendario) (configurado hoy : Nat) (subsanado : Bool) : Bool :=
  !subsanado && decide (configurado < hoy) && !enTermino cal 25 configurado hoy

/-- Art. 143, letra c): efectos de viajero no retirados "en un término de 5 días luego de su arribo
al país". -/
def definitivoPorNoRetirar (cal : Calendario) (arribo hoy : Nat) (retirado : Bool) : Bool :=
  !retirado && decide (arribo < hoy) && !enTermino cal 5 arribo hoy

/-- Art. 143, letra d): con riesgos registrados, el sujeto pasivo "tendrá el término de quince (15)
días" para justificar o corregir; "siempre que no exista presunción de delito". -/
def definitivoPorRiesgo (cal : Calendario) (notificacion hoy : Nat) (corregido delito : Bool) :
    Bool :=
  !corregido && !delito && decide (notificacion < hoy) && !enTermino cal 15 notificacion hoy

/-- Art. 143, letra d): la aduana deposita "el valor en aduana de las mercancías declaradas por el
sujeto pasivo, más un incremento del 20 % del valor en aduana declarado." -/
def depositoAlDeclarante (valorEnAduana : Nat) : Nat := valorEnAduana + porcentaje 20 valorEnAduana

example : depositoAlDeclarante (usd 1000) = usd 1200 := by decide

/-- Art. 143, letra d): la aduana subasta la mercancía "en el término de noventa (90) días". -/
def subastaEnTermino (cal : Calendario) (acreditacion subasta : Nat) : Bool :=
  enTermino cal 90 acreditacion subasta

/-- Art. 143, letra e): el vehículo del turista retenido va a abandono definitivo si
"transcurrido un (1) mes contado a partir de la fecha de retención" no hay acción. Las fechas son
del calendario civil. -/
def definitivoVehiculo (retencion hoy : COGEP.Fecha) (accion : Bool) : Bool :=
  !accion && !hoy.noDespuesDe (COGEP.ultimoDiaDelPlazo retencion 1)

example : definitivoVehiculo ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩ false = false ∧
    definitivoVehiculo ⟨2026, 1, 31⟩ ⟨2026, 3, 1⟩ false = true := by decide

/-! ## Art. 144: errores en la declaración -/

inductive Via where
  | liquidacionComplementaria
  | controlPosterior
  | sinDiferencia
  deriving Repr, DecidableEq

/-- Art. 144: un error del control concurrente a favor del Estado da liquidación complementaria;
"Las liquidaciones complementarias se podrán hacer hasta antes del pago de los tributos, en caso
contrario se someterá el trámite a control posterior." -/
def viaDeCorreccion (diferenciaAFavorDelEstado yaPagado : Bool) : Via :=
  if !diferenciaAFavorDelEstado then .sinDiferencia
  else if yaPagado then .controlPosterior else .liquidacionComplementaria

theorem pagado_va_a_control_posterior : viaDeCorreccion true true = .controlPosterior := rfl

/-- Art. 144: se admiten correcciones "En las mismas condiciones, y siempre que no exista presunción
fundada de delito". Las mismas condiciones son las de la liquidación complementaria: antes del pago
(I-4605). -/
def admiteCorreccion (yaPagado presuncionDeDelito exceptuadaPorNorma : Bool) : Bool :=
  !yaPagado && !presuncionDeDelito && !exceptuadaPorNorma

end LeyesEcuador.COPCI
