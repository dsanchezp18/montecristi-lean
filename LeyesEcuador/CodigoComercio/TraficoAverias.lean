import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos

/-!
# La liquidación de las averías (Código de Comercio, Arts. 1120 a 1140)

Autor: Daniel Sánchez

Los montos están en centavos. Los términos se cuentan en días hábiles con las definiciones del
COGEP; las horas, como número natural.

Lean prueba que el reparto de la avería gruesa a prorrata nunca cobra más que la avería.
-/

namespace LeyesEcuador.CodigoComercio.Averias

open LeyesEcuador.COGEP (Calendario enTermino semanaHabil)

/-! ## Arts. 1120 a 1127: dónde, cuándo y quién -/

inductive Puerto where
  | deReparacion
  | deDescarga
  | deArribada
  | deDestino
  | pactado
  deriving Repr, DecidableEq

/-- Art. 1120: "A falta de convenio entre las partes se observarán las reglas siguientes": la
liquidación se hace "en el puerto de descarga, si fuere ecuatoriano"; si la avería ocurrió fuera
de las aguas del Ecuador o se vendió la carga por arribada forzosa, "en el puerto de arribada"; y
si ocurrió cerca del destino, en él. Cuando ninguna letra dice dónde, el resultado es `none`
(I-4500). -/
def puertoDeLiquidacion (hayConvenio cercaDelDestino fueraDeAguasOVentaPorArribada
    descargaEcuatoriana : Bool) : Option Puerto :=
  if hayConvenio then some .pactado
  else if cercaDelDestino then some .deDestino
  else if fueraDeAguasOVentaPorArribada then some .deArribada
  else if descargaEcuatoriana then some .deDescarga
  else none

/-- El convenio desplaza todas las reglas. -/
theorem el_convenio_manda (a b c : Bool) : puertoDeLiquidacion true a b c = some .pactado := rfl

/-- Art. 1122: "dentro de las cuarenta y ocho horas siguientes a la llegada de la nave al puerto,
el capitán convocará a todos los interesados". -/
def convocatoriaOportuna (horasDesdeLaLlegada : Nat) : Bool := decide (horasDesdeLaLlegada ≤ 48)

/-- Art. 1122: "De no mediar acuerdo alguno, el capitán acudirá ante el juez o autoridad
competente, del puerto del Ecuador"; en el extranjero, "ante el cónsul del Ecuador, si lo
hubiere". -/
inductive Autoridad where
  | acuerdoPrivado
  | juezDelPuerto
  | consulDelEcuador
  | autoridadExtranjera
  deriving Repr, DecidableEq

def quienArregla (acuerdo enElEcuador hayConsul : Bool) : Autoridad :=
  if acuerdo then .acuerdoPrivado
  else if enElEcuador then .juezDelPuerto
  else if hayConsul then .consulDelEcuador
  else .autoridadExtranjera

/-- Art. 1123: la petición de que se declare la avería "sólo podrá formularse dentro del término
de noventa días, contados desde que concluyó la descarga". El Art. 1211 da seis meses a la acción
para declararla (I-4501). -/
def peticionDeDeclaracionEnTermino (cal : Calendario) (finDeDescarga presentacion : Nat) : Bool :=
  enTermino cal 90 finDeDescarga presentacion

/-- Art. 1124: la objeción de legitimidad va "dentro del término de cuarenta y cinco días, contados
desde que se haya recibido la comunicación escrita de la declaración de avería gruesa o desde que
se haya suscrito el compromiso de avería". -/
def objecionEnTermino (cal : Calendario) (comunicacionOCompromiso presentacion : Nat) : Bool :=
  enTermino cal 45 comunicacionOCompromiso presentacion

/-- La objeción presentada el mismo día de la comunicación está en término. -/
example : objecionEnTermino (semanaHabil []) 0 0 = true ∧
    objecionEnTermino (semanaHabil []) 0 70 = false := by decide

/-- Art. 1126: el daño que no se ve al descargar puede reconocerse después de la entrega, "siempre
que se verifique dentro de las cuarenta y ocho horas posteriores a la descarga". El daño a la
vista se reconoce antes de entregar. -/
def reconocimientoOportuno (aLaVista antesDeEntregar : Bool) (horasDesdeLaDescarga : Nat) : Bool :=
  if aLaVista then antesDeEntregar else decide (horasDesdeLaDescarga ≤ 48)

/-- Art. 1126: quien no impugnó puede hacerse parte "siempre que lo hagan antes de la audiencia de
contestación establecida en el procedimiento sumario", y "La sentencia dictada en el juicio de
impugnación, sólo afectará a quienes hayan sido partes en él." Art. 1125: son partes además "el
armador de la nave afectada y quien hubiere solicitado la declaración de avería gruesa o común." -/
def leAfectaLaSentencia (esArmadorOSolicitante impugnoEnTiempo : Bool) (seAdhirio : Option Nat)
    (audiencia : Nat) : Bool :=
  esArmadorOSolicitante || impugnoEnTiempo || seAdhirio.any (fun d => decide (d < audiencia))

/-! ## Arts. 1128 y 1130: el valor de las cosas y el reparto -/

/-- Art. 1128, letra a): las mercancías salvadas "se avaluarán al precio corriente en el puerto de
descarga, deducidos fletes, derechos de aduanas y gastos de desembarque". -/
def valorSalvadoEnDescarga (precioCorriente fletes aduana desembarque : Centavos) : Centavos :=
  precioCorriente - (fletes + aduana + desembarque)

/-- Art. 1128, letra b): liquidando en el puerto de salida, el valor es "el precio de compra con
los gastos, hasta ponerlas a bordo, incluido la prima del seguro, de haberlo". -/
def valorEnPuertoDeSalida (compra gastosHastaABordo prima : Centavos) : Centavos :=
  compra + gastosHastaABordo + prima

/-- Art. 1128, letra e): lo perdido vale lo que las de su clase en el puerto de descarga "con tal
que consten en los conocimientos sus especies y calidades"; si no, las facturas de compra,
"aumentando a su importe los gastos y fletes causados posteriormente". -/
def valorPerdido (constanEnConocimientos : Bool) (precioEnDescarga factura posteriores :
    Centavos) : Centavos :=
  if constanEnConocimientos then precioEnDescarga else factura + posteriores

inductive Aparejo where
  | ancla
  | cadena
  | otro
  deriving Repr, DecidableEq

/-- Art. 1128, letra f): los aparejos inutilizados para salvar la nave se aprecian "descontando el
valor de nuevo a viejo". Art. 1128, letra g): "Esta rebaja no se hará en las anclas y cadenas". -/
def valorDelAparejo (a : Aparejo) (corriente rebaja : Centavos) : Centavos :=
  match a with
  | .otro => corriente - rebaja
  | _ => corriente

/-- Art. 1130: "El capital contribuyente, que se determinará por el importe del valor del
cargamento", el valor de la nave en su estado y "El importe del flete, deducidos los salarios y
alimentos de la tripulación". Las tres partidas se suman (I-4502). -/
def capitalContribuyente (cargamento nave flete salariosYAlimentos : Centavos) : Centavos :=
  cargamento + nave + (flete - salariosYAlimentos)

/-- Art. 1130: la avería gruesa "se distribuirá a prorrata entre los valores llamados a
costearla". -/
def contribuciones (averia : Centavos) (valores : List Centavos) : List Centavos :=
  repartir averia valores

/-- Lo repartido no pasa de la avería. -/
theorem no_se_cobra_mas_que_la_averia (averia : Centavos) (valores : List Centavos) :
    (contribuciones averia valores).sum ≤ averia :=
  repartir_sum_le averia valores

/-- Nave US$ 600.000, carga US$ 300.000 y flete neto US$ 100.000: una avería de US$ 50.000. -/
example : contribuciones (usd 50000) [usd 600000, usd 300000, usd 100000] =
    [usd 30000, usd 15000, usd 5000] := by decide

/-! ## Arts. 1132 a 1136: echazón y contribución -/

/-- Art. 1132: el texto dice que en la echazón, el rompimiento de aparejos "o la pérdida de la nave
al correr el mismo riesgo, no habrá lugar a contribución alguna por avería gruesa". Se lee que no
hay contribución cuando la nave se pierde en el mismo riesgo que se quiso evitar, porque los Arts.
1133, 1135 y 1136 suponen que la echazón sí se contribuye (I-4503). Art. 1133: si la nave se salvó
de ese riesgo y se perdió por otro, lo salvado "continuarán afectos a la contribución de la avería
gruesa". -/
def hayContribucion (perdidaEnElMismoRiesgo _perdidaDespuesPorOtro : Bool) : Bool :=
  !perdidaEnElMismoRiesgo

/-- La pérdida posterior por otro accidente no quita la contribución. Vale por construcción: la
definición no usa ese dato. -/
theorem el_segundo_accidente_no_libera (a b : Bool) :
    hayContribucion a b = hayContribucion a false := rfl

/-- Art. 1133: lo salvado contribuye "según su valor en el estado en que se encuentren, deduciendo
los gastos hechos para su salvamento". -/
def baseTrasSegundoAccidente (valorActual gastosDeSalvamento : Centavos) : Centavos :=
  valorActual - gastosDeSalvamento

/-- Art. 1134: si después se pierden o roban las mercancías, "el capitán no podrá exigir de los
cargadores o consignatarios que contribuyan a la indemnización de la avería, excepto si la pérdida
ocurriere por hecho del mismo dueño o consignatario". -/
def contribuyenPorAparejos (mercanciasPerdidasDespues porHechoDelDueno : Bool) : Bool :=
  !mercanciasPerdidasDespues || porHechoDelDueno

/-- Art. 1135: quien recobra lo arrojado devuelve lo que recibió "deduciendo el importe del
perjuicio causado por la echazón y de los gastos hechos para recobrarlas". -/
def devolucionTrasRecobro (recibido perjuicio gastos : Centavos) : Centavos :=
  recibido - (perjuicio + gastos)

/-- Art. 1135: lo devuelto se distribuye "en la misma proporción con que hubieren contribuido al
pago de la avería". -/
def repartoDeLoDevuelto (devuelto : Centavos) (aportes : List Centavos) : List Centavos :=
  repartir devuelto aportes

theorem devolucion_no_pasa_de_lo_recibido (r p g : Centavos) :
    devolucionTrasRecobro r p g ≤ r := by
  exact Nat.sub_le _ _

/-- Art. 1136: quien recobra sus efectos "sin haber reclamado indemnización, no estará obligado a
contribuir al pago de las averías gruesas que hubieren ocurrido al resto del cargamento después de
la echazón". -/
def contribuyeAAveriaPosterior (recobro reclamoIndemnizacion : Bool) : Bool :=
  !(recobro && !reclamoIndemnizacion)

/-! ## Arts. 1137 a 1140: aprobación y cobro -/

/-- Art. 1137: "La repartición de la avería gruesa no tendrá validez, hasta que haya recaído la
conformidad, o, en su defecto, la aprobación del tribunal". -/
def reparticionValida (conformidad aprobacionDelTribunal : Bool) : Bool :=
  conformidad || aprobacionDelTribunal

/-- Art. 1139: si no pagan "en el término de tres días posteriores al de haber sido a ellos
requerido", se procede contra los efectos salvados. -/
def puedeProcederContraLosEfectos (cal : Calendario) (pagado : Bool)
    (requerimiento hoy : Nat) : Bool :=
  !pagado && decide (requerimiento < hoy) && !enTermino cal 3 requerimiento hoy

/-- Requerido un lunes (día 0): el viernes ya se puede. -/
example : puedeProcederContraLosEfectos (semanaHabil []) false 0 3 = false ∧
    puedeProcederContraLosEfectos (semanaHabil []) false 0 4 = true := by decide

/-- Art. 1140: sin "fianza suficiente", el capitán "podrá diferir la entrega de aquellos hasta que
se haya verificado el pago". -/
def puedeDiferirLaEntrega (dioFianza pagado : Bool) : Bool := !dioFianza && !pagado

end LeyesEcuador.CodigoComercio.Averias
