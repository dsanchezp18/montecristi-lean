import LeyesEcuador.ContratacionPublica.ContratacionAmbito
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion
import LeyesEcuador.COOTAD.CootadReformaGestion

/-!
# Expropiación y transferencia de inmuebles (LOSNCP, Arts. 61 a 65, 68, 69, 71 y 72)

Autor: Daniel Sánchez

Cuánto se puede pagar por un inmueble expropiado, qué pasa si no hay acuerdo, cuándo el dueño puede
exigir que le compren todo el predio y cuándo recupera el bien. El juicio de expropiación está en el
COGEP y la venta directa de inmuebles municipales en el COOTAD: aquí se enlazan sus reglas.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino enPlazo semanaHabil)
open CodigoCivil

/-! ## Arts. 61 y 62: declaratoria, negociación y precio -/

/-- Art. 61: la declaratoria se notifica a propietarios, acreedores y Registrador "dentro del término de
tres (3) días contados desde su expedición." -/
def declaratoriaNotificadaATiempo (cal : Calendario) (expedicion notificacion : Nat) : Bool :=
  enTermino cal 3 expedicion notificacion

/-- Art. 62: el acuerdo directo se busca "dentro del término máximo de treinta (30) días contados desde
la notificación de la resolución respectiva." El inciso siguiente lo llama "plazo establecido en el
inciso anterior" y el Art. 63 "término de negociación": son treinta días hábiles (I-2101). -/
def acuerdoATiempo (cal : Calendario) (notificacion acuerdo : Nat) : Bool :=
  enTermino cal 30 notificacion acuerdo

/-- Art. 62: "El precio acordado no podrá exceder el diez por ciento (10%) sobre el valor del avalúo
registrado en el catastro municipal y sobre el cual se pagó el impuesto predial del año anterior", "del
cual se deducirá la plusvalía proveniente de obras públicas y de otras ajenas a la acción del
propietario." La plusvalía se resta del avalúo y el 10 % se calcula sobre lo que queda (I-2112). -/
def precioMaximoNegociado (avaluo plusvaliaAjena : Centavos) : Centavos :=
  porcentaje 110 (avaluo - plusvaliaAjena)

example : precioMaximoNegociado (usd 100000) 0 = usd 110000 := by decide
example : precioMaximoNegociado (usd 100000) (usd 30000) = usd 77000 := by decide

/-- Art. 63: sin acuerdo, la entidad emite la expropiación "tomando como precio el avalúo establecido" y
pide la ocupación "consignando el cien por ciento (100%) del avalúo certificado por el órgano
competente." Esta vez el texto no resta la plusvalía. -/
def valorConsignadoSinAcuerdo (avaluo : Centavos) : Centavos := avaluo

/-- Si el avalúo es el mismo y la plusvalía ajena pasa de la undécima parte, lo que se consigna sin
acuerdo supera al máximo que se podía pactar. -/
theorem no_negociar_puede_convenir (avaluo plusvalia : Centavos) (h : avaluo < 11 * plusvalia)
    (hp : plusvalia ≤ avaluo) :
    precioMaximoNegociado avaluo plusvalia < valorConsignadoSinAcuerdo avaluo := by
  unfold precioMaximoNegociado valorConsignadoSinAcuerdo porcentaje
  simp only [Centavos] at *
  omega

example : precioMaximoNegociado (usd 110000) (usd 20000) = usd 99000 ∧
    valorConsignadoSinAcuerdo (usd 110000) = usd 110000 := by decide

/-- Sin plusvalía ajena, negociar nunca deja un tope menor que el avalúo. -/
theorem sin_plusvalia_conviene_negociar (avaluo : Centavos) :
    valorConsignadoSinAcuerdo avaluo ≤ precioMaximoNegociado avaluo 0 := by
  unfold precioMaximoNegociado valorConsignadoSinAcuerdo porcentaje
  simp only [Centavos] at *
  omega

/-- Art. 62: los propietarios deben tener pagados los impuestos de la propiedad y, si no, "se deducirán
del precio de venta." Lo que recibe el dueño. -/
def pagoAlPropietario (precio impuestosImpagos : Centavos) : Centavos := precio - impuestosImpagos

/-- Art. 62: "El pago del precio acordado no podrá exceder, en ningún caso, el plazo de un mes contados
a partir de la inscripción de la escritura pública de compraventa." -/
def pagoDelPrecioATiempo (inscripcion pago : Fecha) : Bool :=
  decide (pago.ordinal ≤ (finPlazoMeses inscripcion 1).ordinal)

example : pagoDelPrecioATiempo ⟨2027, 1, 31⟩ ⟨2027, 2, 28⟩ = true ∧
    pagoDelPrecioATiempo ⟨2027, 1, 31⟩ ⟨2027, 3, 1⟩ = false := by decide

/-! ## Art. 63: juicio -/

/-- Qué se puede discutir en la acción de expropiación. -/
inductive PuntoImpugnado where
  | justaValoracion
  | indemnizacion
  | pago
  | utilidadPublica
  | otro
  deriving Repr, DecidableEq

/-- Art. 63: el expropiado impugna "únicamente en cuanto a la determinación de la justa valoración,
indemnización y el pago por la expropiación." -/
def impugnableEnLaExpropiacion : PuntoImpugnado → Bool
  | .justaValoracion => true
  | .indemnizacion => true
  | .pago => true
  | _ => false

/-- Días hábiles que quedan entre la solicitud y la audiencia, contando el día de la solicitud y sin
contar el de la audiencia. -/
def habilesAntes (cal : Calendario) (solicitud audiencia : Nat) : Nat :=
  ((List.range (audiencia - solicitud)).filter (fun i => cal (solicitud + i))).length

/-- Art. 63: el tercero interesado pide intervenir "hasta cinco (5) días hábiles antes de la audiencia
única." -/
def terceroATiempo (cal : Calendario) (solicitud audiencia : Nat) : Bool :=
  decide (5 ≤ habilesAntes cal solicitud audiencia)

/-- Para una audiencia del lunes (día 14) sirve la solicitud del lunes anterior (día 7), no la del
martes. -/
example : terceroATiempo (semanaHabil []) 7 14 = true ∧
    terceroATiempo (semanaHabil []) 8 14 = false := by decide

/-! ## Art. 64: expropiación parcial -/

/-- Art. 64: si queda para el dueño "una parte inferior al quince por ciento (15%) de la propiedad, por
extensión o precio, este podrá exigir que la expropiación incluya a la totalidad del predio." Y la
entidad debe expropiar el resto "si no cumple con el tamaño del lote mínimo exigido por el Gobierno
Autónomo Descentralizado". El primer caso depende de que el dueño lo pida; el segundo no. -/
def debeExpropiarseTodo (extensionTotal extensionRestante precioTotal precioRestante loteMinimo : Nat)
    (elDuenoLoExige : Bool) : Bool :=
  (elDuenoLoExige &&
      COGEP.expropiacionTotal extensionTotal extensionRestante precioTotal precioRestante) ||
    decide (extensionRestante < loteMinimo)

/-- Un predio de 1 000 m² con un resto de 150 m² no baja del 15 %, pero si el lote mínimo es de 200 m²
la entidad tiene que expropiarlo todo. -/
example : debeExpropiarseTodo 1000 150 50000 7500 200 true = true ∧
    COGEP.expropiacionTotal 1000 150 50000 7500 = false := by decide

/-- Si el resto alcanza el lote mínimo y el dueño no pide nada, la expropiación queda parcial. -/
theorem sin_pedido_sigue_parcial (et er pt pr lote : Nat) (h : lote ≤ er) :
    debeExpropiarseTodo et er pt pr lote false = false := by
  have : ¬ er < lote := by omega
  simp [debeExpropiarseTodo, this]

/-! ## Arts. 65 y 68: otros pagos -/

/-- Costos de mudar una industria (Art. 65). -/
structure CostosDeTraslado where
  desmontaje : Centavos
  remocion : Centavos
  transporte : Centavos
  nuevoMontaje : Centavos
  /-- Producción perdida hasta el nuevo montaje. -/
  perjuicioEnLaProduccion : Centavos
  deriving Repr, DecidableEq

/-- Art. 65: si las instalaciones se pueden mudar "dentro de la misma localidad, la indemnización se
reducirá al costo del desmontaje, remoción, transporte y nuevo montaje y al cálculo del perjuicio en la
producción". Si no, se paga el daño completo, "como un componente adicional del pago por la
expropiación." -/
def indemnizacionPorIndustria (puedeTrasladarse : Bool) (danio : Centavos) (c : CostosDeTraslado) :
    Centavos :=
  if puedeTrasladarse then
    c.desmontaje + c.remocion + c.transporte + c.nuevoMontaje + c.perjuicioEnLaProduccion
  else danio

/-- Art. 68: el acreedor hipotecario puede pedir "que el precio a pagar se destine a cubrir el monto de
la deuda, previo acuerdo con el propietario del bien." Sin acuerdo comparece como tercero en el juicio;
el artículo todavía lo remite al "artículo 58.3 de esta Ley", que ya no existe: hoy es el Art. 63
(I-2113). -/
def pagoAlAcreedorHipotecario (acuerdoDelPropietario : Bool) (precio deuda : Centavos) : Centavos :=
  if acuerdoDelPropietario then min precio deuda else 0

/-- Con acuerdo, el acreedor cobra lo mismo que en la sentencia de expropiación total del COGEP (Art.
96, numeral 2, de ese Código). -/
theorem acuerdo_paga_como_la_sentencia (p d : Centavos) :
    pagoAlAcreedorHipotecario true p d = (COGEP.pagoAlAcreedorEnExpropiacionTotal p d).1 := rfl

/-! ## Art. 69: reversión -/

/-- Qué pasó después de la expropiación (Art. 69). -/
inductive CausalDeReversion where
  /-- Numeral 1: el bien no se destinó a su fin. Fecha de inscripción y si hay otro destino de
  utilidad pública declarado antes. -/
  | sinDestinar (inscripcion : Fecha) (otroFinDeUtilidadPublicaDeclarado : Bool)
  /-- Numeral 2: no se pagó. Último día para pagar. -/
  | sinPagar (ultimoDiaParaPagar : Fecha)
  deriving Repr, DecidableEq

/-- Art. 69, numeral 1: el bien no se destina a sus fines "dentro del plazo de dos (2) años, contado
desde la fecha en que quede inscrita en el Registro de la Propiedad la transferencia de dominio. No
cabrá esta causal si el nuevo destino del bien guarda consistencia con otra finalidad de utilidad
pública y de interés social". Último día en que la entidad todavía puede evitar la reversión; `none` si
la causal no cabe. -/
def ultimoDiaParaEvitarla : CausalDeReversion → Option Fecha
  | .sinDestinar f otro => if otro then none else some (finPlazoAnios f 2)
  | .sinPagar f => some f

/-- Art. 69: la reversión se pide "en el plazo de tres (3) años contados a partir de la configuración de
la causal". -/
def puedePedirReversion (c : CausalDeReversion) (hoy : Fecha) : Bool :=
  match ultimoDiaParaEvitarla c with
  | none => false
  | some f => decide (f.ordinal < hoy.ordinal) &&
      decide (hoy.ordinal ≤ (finPlazoAnios f 3).ordinal)

/-- Terreno inscrito el 1 de marzo de 2026 y sin usar: la reversión se pide desde el 2 de marzo de 2028
hasta el 1 de marzo de 2031. -/
example : puedePedirReversion (.sinDestinar ⟨2026, 3, 1⟩ false) ⟨2028, 3, 1⟩ = false ∧
    puedePedirReversion (.sinDestinar ⟨2026, 3, 1⟩ false) ⟨2028, 3, 2⟩ = true ∧
    puedePedirReversion (.sinDestinar ⟨2026, 3, 1⟩ false) ⟨2031, 3, 1⟩ = true ∧
    puedePedirReversion (.sinDestinar ⟨2026, 3, 1⟩ false) ⟨2031, 3, 2⟩ = false := by decide

/-- Art. 69, numeral 3: también revierte "Cuando no se hubiere iniciado la acción" de expropiación "en
caso de inexistencia de acuerdo, dentro del término de treinta (30) días contados desde la finalización
del plazo de negociación". Con acuerdo no hay nada que demandar y la causal no cabe. `demanda` es el día
en que se presentó, si se presentó; la que se adelanta al fin de la negociación también cuenta. -/
def causalPorNoDemandar (cal : Calendario) (huboAcuerdo : Bool) (finDeLaNegociacion hoy : Nat)
    (demanda : Option Nat) : Bool :=
  !huboAcuerdo && match demanda with
    | some d => !(decide (d ≤ finDeLaNegociacion) || enTermino cal 30 finDeLaNegociacion d)
    | none => decide (finDeLaNegociacion < hoy) && !enTermino cal 30 finDeLaNegociacion hoy

set_option maxRecDepth 4000 in
/-- Fin de la negociación el lunes 0: se demanda hasta el lunes 42. -/
example : causalPorNoDemandar (semanaHabil []) false 0 42 none = false ∧
    causalPorNoDemandar (semanaHabil []) false 0 43 none = true := by decide

/-- La demanda presentada el mismo día en que termina la negociación evita la reversión. -/
example : causalPorNoDemandar (semanaHabil []) false 0 100 (some 0) = false := by decide

/-- La compra directa pactada no se revierte por falta de demanda. -/
theorem con_acuerdo_no_hace_falta_demandar (cal : Calendario) (f h : Nat) (d : Option Nat) :
    causalPorNoDemandar cal true f h d = false := by
  simp [causalPorNoDemandar]

/-! ## Art. 71: transferencias sin subasta -/

/-- Art. 71: entre entidades públicas que se ponen de acuerdo "no se requerirá de declaratoria de
utilidad pública o interés social". -/
def requiereDeclaratoria (ambasPublicas hayAcuerdo : Bool) : Bool := !(ambasPublicas && hayAcuerdo)

/-- Art. 71: "Los bienes de uso público no estarán sujetos a procesos expropiatorios", y entre
entidades se transfieren de mutuo acuerdo "siempre que no se afecte la finalidad al uso o servicio
público del bien." -/
def bienDeUsoPublicoTransferible (mutuoAcuerdo conservaSuFinalidad : Bool) : Bool :=
  mutuoAcuerdo && conservaSuFinalidad

/-- Art. 71, inciso agregado en diciembre de 2026: "Se exceptúan del procedimiento de pública subasta o
remate las transferencias de dominio de bienes inmuebles de dominio privado de los gobiernos autónomos
descentralizados municipales y metropolitanos" a favor de arrendatarios cumplidos o posesionarios de
buena fe, "de conformidad con las condiciones, requisitos y procedimientos establecidos en el artículo
445" del COOTAD. Se usa la regla de ese artículo. -/
def ventaSinSubasta (municipalOMetropolitano dominioPrivado : Bool) (c : COOTAD.Comprador)
    (vinculo : COOTAD.VinculoConElGAD) (predioProhibido informesPrevios : Bool) : Bool :=
  municipalOMetropolitano && dominioPrivado &&
    COOTAD.ventaDirectaValida c vinculo predioProhibido informesPrevios

/-- La excepción es solo de municipios: un gobierno provincial va a subasta aunque el arrendatario haya
cumplido. -/
theorem provincia_va_a_subasta (d : Bool) (c : COOTAD.Comprador) (v : COOTAD.VinculoConElGAD)
    (p i : Bool) : ventaSinSubasta false d c v p i = false := by
  simp [ventaSinSubasta]

/-! ## Art. 72: asociaciones público-privadas -/

/-- Art. 72, numeral 1: si el socio privado financia el inmueble, "el requisito de certificación y
disponibilidad presupuestaria" se reemplaza por "un certificado acerca de la modalidad de
financiamiento empleada para la ejecución del proyecto". El procedimiento es el de los Arts. 61 a 63,
aunque el texto diga "artículo precedente" (I-2113). -/
def respaldoFinancieroSuficiente (esAPP financiaElSocioPrivado certificacionPresupuestaria
    certificadoDeFinanciamiento : Bool) : Bool :=
  if esAPP && financiaElSocioPrivado then certificadoDeFinanciamiento
  else certificacionPresupuestaria

/-- Art. 72, numeral 3: consignado el precio, el juez dispone "la ocupación del respectivo bien en un
plazo no mayor a quince días". -/
def ocupacionATiempoEnAPP (providencia ocupacion : Nat) : Bool := enPlazo 15 providencia ocupacion

/-- Lo que se hace el mismo día en que empieza la cuenta está a tiempo: notificar la declaratoria,
llegar a un acuerdo y ocupar el bien. -/
example : declaratoriaNotificadaATiempo (semanaHabil []) 0 0 = true ∧
    acuerdoATiempo (semanaHabil []) 0 0 = true ∧ ocupacionATiempoEnAPP 0 0 = true := by decide

end LeyesEcuador.ContratacionPublica
