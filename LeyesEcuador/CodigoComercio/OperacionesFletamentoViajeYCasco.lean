import LeyesEcuador.CodigoComercio.OperacionesFletamentoPorTiempo

/-!
# Fletamento por viaje y a casco desnudo (Código de Comercio, Arts. 963 a 969, 971, 973 a 979 y 981 a 986)

Autor: Daniel Sánchez

Los montos están en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Obligaciones en el viaje (Arts. 963 a 967) -/

/-- Art. 963: "El fletante no podrá sustituir por otra, la nave objeto del contrato, salvo
estipulación en contrario." -/
def puedeSustituirLaNave (estipulado : Bool) : Bool := estipulado

/-- Art. 964: "La omisión en el contrato de una o más de las enunciaciones precedentes no afectará a
la validez de tal contrato." A diferencia del Art. 950, no pide buena fe. -/
def viajeValidoPeseALaOmision (_omite _buenaFe : Bool) : Bool := true

theorem el_viaje_no_exige_buena_fe :
    viajeValidoPeseALaOmision true false = true ∧ omisionNoInvalida true false = false := by decide

/-- Art. 965: el fletante responde de los daños por mal estado, "a menos que pruebe que fueron
consecuencia de un vicio oculto de ella no susceptible de ser advertido con la debida diligencia." -/
def fletanteDeViajePorLaCarga (malEstado pruebaVicioOcultoInadvertible : Bool) : Bool :=
  malEstado && !pruebaVicioOcultoInadvertible

/-- Art. 966: si no pone la nave en las condiciones, fecha y lugar convenidos, el fletador "podrá
resolver el contrato mediante comunicación por escrito al fletante." -/
def fletadorPuedeResolver (condiciones fecha lugar comunicaPorEscrito : Bool) : Bool :=
  !(condiciones && fecha && lugar) && comunicaPorEscrito

/-- Art. 967: designa el fletador, "salvo que el contrato de fletamento los haya preestablecido."; si
calla, o varios fletadores no se ponen de acuerdo, "corresponderá al fletante elegir dicho lugar o
sitio." `none` es el sitio del contrato. -/
def quienDesignaElSitio (preestablecido fletadorLoExpresa hayAcuerdo : Bool) : Option Parte :=
  if preestablecido then none
  else if fletadorLoExpresa && hayAcuerdo then some .fletador else some .fletante

/-! ## Antes y durante el zarpe (Arts. 968, 969, 976 a 979) -/

inductive Suceso where
  | guerraOInterdiccion
  | bloqueoOPeste
  | prohibicionDeRecibirLaCarga
  | embargoODetencion
  | inhabilitacionSinCulpa
  | prohibicionDeComerciar
  | otroQueImposibilita
  | cierreDelPuerto
  | impedimentoTemporal
  deriving Repr, DecidableEq

inductive Efecto where
  | termina
  | seSuspende
  deriving Repr, DecidableEq

/-- Art. 968: el contrato "se rescindirá" si ocurre antes de hacerse a la mar alguno de sus casos.
Art. 976: "El contrato quedará resuelto sin derecho a indemnización de perjuicios para ninguna de
las partes". Art. 969: por cerramiento del puerto u otra causa pasajera "el fletamento subsistirá,
sin que ninguna de las partes tenga derecho a reclamar perjuicios." Art. 977: el impedimento
temporal deja la ejecución "suspendida por todo el tiempo que dure el impedimento." El embargo de la
letra d) del Art. 968, "Por embargo o detención de la nave ordenado por autoridad competente.",
termina el contrato aunque sea breve (I-4404). -/
def efectoAntesDelZarpe : Suceso → Efecto
  | .cierreDelPuerto | .impedimentoTemporal => .seSuspende
  | _ => .termina

/-- Art. 977: en el impedimento temporal durante el viaje "no habrá lugar a aumento del flete". Si
el fletador descarga mientras dura, paga "un flete proporcional que se acordará entre las partes o
determinado por autoridad competente." -/
def fleteTrasImpedimento (flete _diasDeImpedimento : Nat) (proporcionalPorDescarga : Option Nat) :
    Nat :=
  proporcionalPorDescarga.getD flete

/-- Art. 978: salvo pacto, el flete "será exigible desde el momento en que terminan las tareas de
carga respectivas." -/
def fleteExigible (pactoDistinto exigibleSegunPacto cargaTerminada : Bool) : Bool :=
  if pactoDistinto then exigibleSegunPacto else cargaTerminada

/-- Art. 978: detenida la nave definitivamente sin culpa del fletante, se paga un flete en reemplazo
"que será acordado entre las partes, salvo si se hubiere pactado un flete ganado a todo evento." -/
def fleteTrasDetencion (ganadoATodoEvento : Bool) (pactado reemplazo : Nat) : Nat :=
  if ganadoATodoEvento then pactado else reemplazo

/-- Art. 979: en el fletamento total puede descargar en otro puerto de la ruta, "pero deberá pagar el
flete total estipulado por el viaje, así como todos los gastos" de la desviación. -/
def pagoPorDescargaAnticipada (fleteTotal gastosDeDesviacion : Nat) : Nat :=
  fleteTotal + gastosDeDesviacion

/-! ## Estadías (Arts. 971, 973 a 975) -/

/-- Art. 971: el fletante puede resolver "cuando el tiempo de sobrestadía exceda a un número de días
calendario igual a los días laborales de la estadía." -/
def puedeResolverPorSobrestadia (diasDeSobrestadia diasLaboralesDeEstadia : Nat) : Bool :=
  decide (diasLaboralesDeEstadia < diasDeSobrestadia)

example : puedeResolverPorSobrestadia 5 5 = false ∧ puedeResolverPorSobrestadia 6 5 = true := by
  decide

/-- Art. 973: vencida la sobreestadía con carga parcial, si el fletante zarpa "el fletador deberá
pagarle el flete íntegro."; si resuelve, el fletador "deberá pagar la mitad del flete convenido, si
el fletante no prueba un perjuicio mayor." La descarga va aparte, por su cuenta. -/
def pagoPorCargaParcial (resuelve : Bool) (flete perjuicioProbado descarga : Nat) : Nat :=
  if resuelve then max (flete / 2) perjuicioProbado + descarga else flete

example : pagoPorCargaParcial false (usd 1000) 0 0 = usd 1000 ∧
    pagoPorCargaParcial true (usd 1000) 0 (usd 50) = usd 550 := by decide

/-- Art. 974: "La indemnización por sobrestadía se considerará como suplemento del flete." y "Las
fracciones de día se pagarán a prorrata del importe diario resuelto." En horas. -/
def sobrestadia (importeDiario horas : Nat) : Nat := importeDiario * horas / 24

/-- Art. 975: si carga o descarga en menos tiempo, la compensación es la convenida o "una base igual
a la mitad de la suma que corresponda la sobrestadía." -/
def compensacionPorPronto (convenida : Option Nat) (importeDiario horasAhorradas : Nat) : Nat :=
  convenida.getD (sobrestadia importeDiario horasAhorradas / 2)

example : sobrestadia (usd 240) 36 = usd 360 ∧ compensacionPorPronto none (usd 240) 36 = usd 180 :=
  by decide

/-! ## Casco desnudo (Arts. 981 a 986) -/

/-- Art. 981: "El flete se devengará, salvo estipulación de las partes, por períodos anticipados."
Se debe entero el período ya iniciado (I-4405). -/
def periodosDevengados (diasTranscurridos diasPorPeriodo : Nat) : Nat :=
  diasTranscurridos / diasPorPeriodo + 1

/-- Art. 982: puede "subfletar o ceder el contrato, con autorización escrita del fletante." Es lo
contrario del Art. 945. -/
def puedeSubfletarCascoDesnudo (autorizacionEscrita : Bool) : Bool := autorizacionEscrita

theorem sin_clausula_solo_subfleta_el_no_desnudo :
    puedeSubfletar false = true ∧ puedeSubfletarCascoDesnudo false = false := by decide

/-- Art. 983: son del fletante las reparaciones "debidos a vicios ocultos." Art. 984: del fletador
las que "no tengan su origen en algún vicio oculto de la nave." -/
def reparaEnCascoDesnudo (vicioOculto : Bool) : Parte :=
  if vicioOculto then .fletante else .fletador

/-- Art. 983: inmovilizada por vicio oculto, "no se pagará flete alguno durante el periodo que dure
dicha inmovilización." -/
def fleteCascoDesnudo (fleteDiario dias diasInmovilizadaPorVicioOculto : Nat) : Nat :=
  fleteDiario * (dias - diasInmovilizadaPorVicioOculto)

/-- Art. 984: violar el uso convenido "dará derecho al fletante para solicitar la terminación del
contrato y exigir del fletador las indemnizaciones". -/
def puedePedirTerminacion (acordeATecnica acordeAlContrato : Bool) : Bool :=
  !(acordeATecnica && acordeAlContrato)

/-- Art. 985: son del fletador "todos los gastos de explotación de la nave." y responde ante el
fletante "por todos los reclamos de terceros" nacidos de la explotación. -/
def respondeElFletadorPorTerceros (nacidoDeLaExplotacion : Bool) : Bool := nacidoDeLaExplotacion

/-- Art. 986: restituye en las condiciones recibidas, "salvo el desgaste ocasionado por su uso normal
o convenido." -/
def danioACargoAlRestituir (deterioro desgasteNormal : Nat) : Nat := deterioro - desgasteNormal

end LeyesEcuador.CodigoComercio.Operaciones
