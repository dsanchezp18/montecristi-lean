import LeyesEcuador.Basico

/-!
# Suministro y arrendamiento de locales comerciales (Código de Comercio, Arts. 399 a 420)

Autor: Daniel Sánchez
-/

namespace LeyesEcuador.CodigoComercio.SuministroYLocales

/-- Art. 399: por bienes no determinados se paga "el precio medio que las cosas o servicios
suministrados tengan en el día y en el lugar del aprestamiento", más despacho y transporte. -/
def precioDelRequerimiento (determinado : Option Nat) (precioMedio despacho : Nat) : Nat :=
  match determinado with
  | some p => p
  | none => precioMedio + despacho

/-- Art. 400: el precio señalado para unos bienes se presume para los de la misma especie, "salvo
demostrarse que se ha producido una sustancial variación en las condiciones de precio en el
mercado." -/
def precioPresumido (pactado actual : Nat) (variacionSustancialProbada : Bool) : Nat :=
  if variacionSustancialProbada then actual else pactado

/-- Art. 409: "El contrato de arrendamiento de locales comerciales no podrá adoptar la forma de
concesión mercantil de local". -/
def formaPermitida (comoConcesionMercantil : Bool) : Bool := !comoConcesionMercantil

inductive Destino where
  | vivienda
  | viviendaTaller
  | viviendaNegocio
  | empresarial
  deriving Repr, DecidableEq

/-- Art. 413: son de uso comercial los no comprendidos en "vivienda, vivienda-taller y
vivienda-negocio" y tomados para actividades empresariales. El texto dice del giro del "ente
arrendador" (I-4114). -/
def esComercial : Destino → Bool
  | .empresarial => true
  | _ => false

/-- Art. 415: el arrendatario restituye el local como lo recibió, con el desgaste del uso normal,
y no responde del daño por "caso fortuito o fuerza mayor." -/
def respondeAlRestituir (desgasteNormal casoFortuito : Bool) : Bool :=
  !desgasteNormal && !casoFortuito

/-- Art. 416: el arrendador paga las reparaciones mayores "a menos que el daño sea imputable al
arrendatario." -/
def reparacionMayorDelArrendador (imputableAlArrendatario : Bool) : Bool :=
  !imputableAlArrendatario

/-- Art. 416: el arrendatario notifica "dentro de los cinco días siguientes a la detección de la
falla o daño". -/
def notificoATiempo (deteccion notificacion : Nat) : Bool := decide (notificacion ≤ deteccion + 5)

/-- Art. 417: las mejoras autorizadas se abonan al terminar, "salvo pacto en contrario"; las no
autorizadas "quedarán en beneficio del local y, por ende, del arrendador." -/
def abonoPorMejoras (autorizadas pactoEnContrario : Bool) (valor : Nat) : Nat :=
  if autorizadas && !pactoEnContrario then valor else 0

theorem sin_autorizacion_no_se_abona (p : Bool) (v : Nat) : abonoPorMejoras false p v = 0 := rfl

/-- Art. 418: las instalaciones son del arrendador salvo pacto; para que el arrendatario responda
debe adjuntarse el detalle de su estado, y "sin el precitado documento, no podrá imputarse ningún
incumplimiento a cargo del arrendatario." -/
def respondeElArrendatarioPorServicios (pactaHacerseCargo detalleAdjunto culpaODolo : Bool) :
    Bool :=
  culpaODolo || (pactaHacerseCargo && detalleAdjunto)

/-- Art. 420: el arrendatario no está obligado a comprar los muebles del local "a menos que el
arrendatario manifieste voluntariamente su interés en adquirir dichos bienes muebles." -/
def debeComprarLosMuebles (manifiestaInteres _loExigeElArrendador : Bool) : Bool :=
  manifiestaInteres

theorem la_exigencia_no_obliga : debeComprarLosMuebles false true = false := rfl

end LeyesEcuador.CodigoComercio.SuministroYLocales
