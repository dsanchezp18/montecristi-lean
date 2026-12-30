import LeyesEcuador.Basico

/-!
# Riesgo, daños y restituciones en la compraventa (Código de Comercio, Arts. 340 a 354)

Autor: Daniel Sánchez
-/

namespace LeyesEcuador.CodigoComercio.Riesgo

/-- Art. 340: "El riesgo se transfiere al comprador una vez perfeccionado el contrato." La pérdida
posterior no libera del precio, salvo acto u omisión, fraude o culpa del vendedor o vicio
"interno y oculto." -/
def debePagarPeseALaPerdida (riesgoTransmitido culpaDelVendedor viciOculto : Bool) : Bool :=
  riesgoTransmitido && !culpaDelVendedor && !viciOculto

/-- Cómo se entrega. -/
inductive Modo where
  /-- Con transporte, sin lugar determinado. -/
  | primerPorteador
  /-- Con transporte, en un lugar determinado. -/
  | porteadorEnLugar
  /-- Vendida en tránsito. -/
  | enTransito
  /-- El comprador retira en un lugar distinto de un establecimiento del vendedor. -/
  | retiroEnOtroLugar
  /-- Los demás casos. -/
  | otros
  deriving Repr, DecidableEq

structure Hechos where
  celebrado : Bool
  identificadas : Bool
  enPoderDelPorteador : Bool
  enElLugarDeterminado : Bool
  compradorSeHizoCargo : Bool
  aDisposicionConAviso : Bool
  rehusaEnIncumplimiento : Bool
  debeEfectuarseLaEntrega : Bool
  vendedorCalloLaPerdida : Bool
  deriving Repr, DecidableEq

/-- Arts. 341 a 343: Art. 341: el riesgo pasa cuando las mercaderías "se pongan en poder del primer
transportista o porteador" y nunca antes de estar identificadas. Art. 342: en tránsito pasa
"desde el momento de la celebración del contrato.", salvo que el vendedor callara la pérdida que
conocía; no se modela que "así resultare de las circunstancias" un momento anterior. Art. 343: en
los demás casos, cuando el comprador se hace cargo o, "si no lo hace a su debido tiempo", cuando
están a su disposición e incumple al rehusarlas; si retira en otro lugar, "cuando deba efectuarse la
entrega" y sepa que están a su disposición. Prevalecen sobre la regla general del Art. 340 (I-4109).
-/
def riesgoDelComprador (m : Modo) (h : Hechos) : Bool :=
  match m with
  | .primerPorteador => h.enPoderDelPorteador && h.identificadas
  | .porteadorEnLugar => h.enPoderDelPorteador && h.enElLugarDeterminado && h.identificadas
  | .enTransito => h.celebrado && !h.vendedorCalloLaPerdida
  | .retiroEnOtroLugar => h.identificadas &&
      (h.compradorSeHizoCargo || (h.debeEfectuarseLaEntrega && h.aDisposicionConAviso))
  | .otros => h.identificadas &&
      (h.compradorSeHizoCargo || (h.aDisposicionConAviso && h.rehusaEnIncumplimiento))

theorem sin_identificar_no_pasa_fuera_de_transito (m : Modo) (h : Hechos) (hm : m ≠ .enTransito)
    (hi : h.identificadas = false) : riesgoDelComprador m h = false := by
  cases m <;> simp_all [riesgoDelComprador]

/-- Art. 342: si el vendedor sabía o debía saber de la pérdida y no lo reveló, "el riesgo de la
pérdida o deterioro será de cuenta del vendedor." -/
def riesgoDelVendedorEnTransito (sabia revelo : Bool) : Bool := sabia && !revelo

/-- Art. 345: puede diferir el cumplimiento quien ve manifiesto que la otra parte no cumplirá una
parte sustancial; debe "proceder al cumplimiento si esta última da seguridades suficientes". -/
def puedeDiferir (manifiestoIncumplimiento daSeguridades : Bool) : Bool :=
  manifiestoIncumplimiento && !daSeguridades

/-- Art. 347: la indemnización "comprenderá el valor del daño emergente y el del lucro cesante". -/
def indemnizacion (danoEmergente lucroCesante : Nat) : Nat := danoEmergente + lucroCesante

/-- Art. 349: no responde quien prueba caso fortuito o fuerza mayor; si el impedimento solo demora
y la ejecución sigue útil, "el plazo del contrato se entenderá prorrogado por el tiempo que dure
el impedimento." -/
def plazoProrrogado (plazo impedimento : Nat) (utilTodavia : Bool) : Nat :=
  if utilTodavia then plazo + impedimento else plazo

/-- Art. 349: con un tercero encargado, la parte se exonera solo "si el tercero encargado de la
ejecución también estuviera exonerado". -/
def exonerado (fuerzaMayorPropia porTercero terceroExonerado : Bool) : Bool :=
  if porTercero then fuerzaMayorPropia && terceroExonerado else fuerzaMayorPropia

inductive Clausula where
  | solucionDeControversias
  | efectosDeLaTerminacion
  | indemnizacionDebida
  | otraObligacion
  deriving Repr, DecidableEq

/-- Art. 351: la terminación libera a las partes, pero no afecta a las estipulaciones "relativas a
la solución de controversias" ni a las que regulan sus efectos, y queda a
salvo "la indemnización de daños y perjuicios que pueda ser debida." -/
def sobreviveALaTerminacion : Clausula → Bool
  | .otraObligacion => false
  | _ => true

/-- Art. 352: el vendedor que restituye el precio abona "los intereses correspondientes a partir de
la fecha en que se haya efectuado el pago." El interés es dato, en centavos por día. -/
def restitucionDelVendedor (precio interesDiario pago hoy : Nat) : Nat :=
  precio + interesDiario * (hoy - pago)

/-- Art. 352: el comprador abona un importe equivalente a los intereses del precio "contados desde
que fue entregada". -/
def abonoDelComprador (interesDiario entrega hoy : Nat) : Nat := interesDiario * (hoy - entrega)

theorem vendedor_devuelve_al_menos_el_precio (p i a h : Nat) :
    p ≤ restitucionDelVendedor p i a h := Nat.le_add_right _ _

/-- Art. 353: el vendedor conserva las mercaderías y las puede retener "hasta que haya obtenido
del comprador el reembolso de los gastos razonables". Art. 354: el comprador que va a
rechazarlas tiene el mismo derecho contra el vendedor. -/
def puedeRetener (gastosRazonables reembolsado : Nat) : Bool :=
  decide (reembolsado < gastosRazonables)

/-- Art. 354: en destino, el comprador que rechaza debe tomar posesión por cuenta del vendedor si
puede "sin pago del precio y sin inconvenientes ni gastos excesivos", y no si el vendedor o su
encargado está presente. -/
def debeTomarPosesion (sinPagarPrecio sinGastosExcesivos vendedorPresente : Bool) : Bool :=
  sinPagarPrecio && sinGastosExcesivos && !vendedorPresente

end LeyesEcuador.CodigoComercio.Riesgo
