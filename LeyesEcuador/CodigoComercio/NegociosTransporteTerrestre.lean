import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos

/-!
# Transporte terrestre de pasajeros y mercancías (Código de Comercio, Arts. 798 a 841)

Autor: Daniel Sánchez

Los montos están en centavos y los plazos en días.

Lean prueba que el caso fortuito carga al generador salvo falta del transportista, y que el
privilegio del porteador termina a los sesenta días.
-/

namespace LeyesEcuador.CodigoComercio.Transporte

open COGEP (Calendario enTermino)

/-! ## Arts. 798 a 808: pasajeros -/

/-- Art. 798: el contrato se suspende unilateralmente "por caso fortuito o fuerza mayor que no
permitan continuar con su operación." -/
def puedeSuspender (casoFortuitoOFuerzaMayor impideContinuar : Bool) : Bool :=
  casoFortuitoOFuerzaMayor && impideContinuar

/-- Art. 799: las unidades deben constar registradas y tener "los respectivos títulos
habilitantes vigentes y emitidos por la autoridad competente." -/
def flotaApta (unidades : List (Bool × Bool)) : Bool :=
  unidades.all (fun u => u.1 && u.2)

/-- Art. 801: el equipaje se reclama "solo con su exhibición y posterior entrega" del talón. -/
def puedeReclamarEnDestino (exhibeTalon entregaTalon : Bool) : Bool := exhibeTalon && entregaTalon

structure Pasaje where
  origenYDestino : Bool
  ruta : Bool
  hora : Bool
  nombre : Bool
  asiento : Bool
  equipajePermitido : Bool
  deriving Repr, DecidableEq

/-- Art. 802: en el pasaje "se deberá detallar: origen y destino, ruta, hora, nombre del pasajero,
asiento o localidad, y capacidad de equipaje permitida." -/
def pasajeCompleto (p : Pasaje) : Bool :=
  p.origenYDestino && p.ruta && p.hora && p.nombre && p.asiento && p.equipajePermitido

/-- Art. 803: entregado el equipaje, "el pasajero deberá acreditar su entrega, y el total del
importe si hubiere declarado su contenido." Art. 804: no responden del dinero, alhajas,
documentos o efectos de gran valor "cuando no se hubiere declarado su contenido." -/
def respondePorElObjeto (entregaAcreditada deGranValor declarado : Bool) : Bool :=
  entregaAcreditada && (!deGranValor || declarado)

/-- Art. 805: "Se presume que el equipaje y su contenido están en buenas condiciones al momento de
ser entregados." El transportista puede negar el deteriorado, peligroso o dudoso. -/
def puedeNegarEquipaje (deteriorado peligroso dudosaProcedencia : Bool) : Bool :=
  deteriorado || peligroso || dudosaProcedencia

/-- Art. 806: en caso fortuito o fuerza mayor "el transportista no será responsable de los daños
producidos al pasajero ni al equipaje." Art. 808: la operadora debe tener seguro de
responsabilidad. -/
def respondeAlPasajero (consignadoOAbordo casoFortuitoOFuerzaMayor : Bool) : Bool :=
  consignadoOAbordo && !casoFortuitoOFuerzaMayor

/-- Art. 807: reclamo "dentro de quince días posteriores a la fecha en la que fue o debió ser
entregado el equipaje". Se cuentan de calendario (I-4311). -/
def reclamoDirectoATiempo (entrega reclamo : Nat) : Bool := decide (reclamo ≤ entrega + 15)

/-- Art. 808: las operadoras de pasajeros "deberán contar de manera obligatoria con un seguro de
responsabilidad". -/
def operadoraPuedeServir (tieneSeguro : Bool) : Bool := tieneSeguro

/-! ## Arts. 810 a 813: el contrato de mercancías -/

/-- Art. 810: no necesita constar por escrito, "siempre que la carga sea transportada con la
correspondiente guía de remisión o carta de porte." -/
def perfeccionadoSinEscrito (conGuia : Bool) : Bool := conGuia

structure Guia where
  fechadaYFirmada : Bool
  porDuplicado : Bool
  partes : Bool
  descripcionYPeso : Bool
  origenYEntrega : Bool
  flete : Bool
  valorDeclarado : Bool
  deriving Repr, DecidableEq

/-- Art. 811: la guía "deberá estar fechada y firmada, será expedida por duplicado"; lleva partes,
descripción, lugares y flete, y la "Declaración del valor de las mercancías o bienes, de ser el
caso." -/
def guiaCompleta (g : Guia) (hayQueDeclararValor : Bool) : Bool :=
  g.fechadaYFirmada && g.porDuplicado &&
    g.partes && g.descripcionYPeso && g.origenYEntrega && g.flete &&
    (!hayQueDeclararValor || g.valorDeclarado)

/-- Art. 812: la carga va embalada, con los documentos, y el generador garantiza que "no supere
los límites de pesos y dimensiones autorizados por la autoridad competente." -/
def entregaDeCargaCorrecta (embalada documentos dentroDeLimites : Bool) : Bool :=
  embalada && documentos && dentroDeLimites

/-- Art. 813: sin contrato, sin enunciar el estado o solo con guía, "el transportista asume que la
carga ha sido entregada en buenas condiciones." -/
def presumeBuenEstado (hayContrato estadoEnunciado : Bool) : Bool :=
  !hayContrato || !estadoEnunciado

/-! ## Arts. 815 a 825: el generador de carga -/

/-- Art. 815: si el generador no entrega en tiempo y lugar, el transportista puede terminar y
exigir "la mitad" del flete estipulado. -/
def pagoPorNoEntregar (flete : Centavos) : Centavos := flete / 2

/-- Art. 815: si en cambio continúa, se paga "el aumento de costos que hubiera ocasionado el
retraso". -/
def pagoPorEntregaTardia (termina : Bool) (flete aumento : Centavos) : Centavos :=
  if termina then pagoPorNoEntregar flete else flete + aumento

/-- Art. 816: la demora del consignatario en recibir "causará el pago de daños, perjuicios y
gastos". -/
def pagoPorDemoraAlRecibir (danios perjuicios gastos : Centavos) : Centavos :=
  danios + perjuicios + gastos

/-- Art. 817: los daños por falta de documentos son del generador, "siempre que esta obligación no
fuere del transportador." -/
def generadorRespondePorDocumentos (obligacionDelTransportador : Bool) : Bool :=
  !obligacionDelTransportador

inductive Carga where
  | generadorODestinatario
  | transportista
  deriving Repr, DecidableEq

structure Averia where
  casoFortuito : Bool
  doloOCulpaDelTransportista : Bool
  sinCuidadosTrasElAccidente : Bool
  sinSeguirRecomendaciones : Bool
  deriving Repr, DecidableEq

/-- Art. 818: el caso fortuito lo asume el generador, destinatario o consignatario; "El
transportista será responsable únicamente en los siguientes casos": dolo o culpa, falta de
cuidados tras un accidente, o no seguir las recomendaciones. -/
def quienAsume (a : Averia) : Carga :=
  if a.doloOCulpaDelTransportista || a.sinCuidadosTrasElAccidente || a.sinSeguirRecomendaciones
  then .transportista else .generadorODestinatario

theorem sin_falta_no_responde (f : Bool) :
    quienAsume ⟨f, false, false, false⟩ = .generadorODestinatario := rfl

/-- Art. 819: aunque no sea dueño, el generador es solidario "siempre que no sean de
responsabilidad exclusiva del transportador." -/
def generadorSolidario (exclusivaDelTransportador : Bool) : Bool := !exclusivaDelTransportador

/-- Art. 820: "En ningún caso el generador de carga podrá hacer responsable al transportista".
Art. 820: no se hace responsable al transportista de lo que "no fue debidamente detallada";
tampoco se puede pretender una calidad superior. -/
def valorExigible (detallada : Bool) (valorReal valorDetallado : Centavos) : Centavos :=
  if detallada then min valorReal valorDetallado else 0

/-- Art. 821: se puede cambiar el destino "siempre que el nuevo punto se encuentre en camino",
con la documentación nueva. -/
def debeEntregarEnNuevoDestino (enCamino documentacion : Bool) : Bool := enCamino && documentacion

/-- Art. 823: si el destinatario no recibe, los gastos son del generador, "siempre que supere el
plazo convenido para la entrega" y la mercancía esté como se recibió. -/
def generadorAsumeElRechazo (superaElPlazo mismasCondiciones segunContrato : Bool) : Bool :=
  superaElPlazo && mismasCondiciones && segunContrato

/-- Art. 824: "el consignatario no podrá retirar en destino las mercaderías, si el porte o flete no
estuviere completamente pagado." -/
def puedeRetirar (flete pagado : Centavos) : Bool := decide (flete ≤ pagado)

/-- Art. 825: el propietario tiene preferencia sobre los demás acreedores del porteador "con el
valor del vehículo de transporte." -/
def cobroPreferenteSobreElVehiculo (indemnizacion valorDelVehiculo : Centavos) : Centavos :=
  min indemnizacion valorDelVehiculo

/-! ## Arts. 826 a 840: el transportista -/

/-- Art. 826: el incumplimiento le impone los daños al generador, destinatario o consignatario
"si así lo define el contrato." -/
def respondePorIncumplir (incumple contratoLoDefine : Bool) : Bool := incumple && contratoLoDefine

/-- Art. 828: desviar la ruta hace responsable al porteador, "salvo que el cambio de ruta fuera
necesario por caso fortuito o fuerza mayor." -/
def respondePorDesvio (desvio necesarioPorFuerzaMayor : Bool) : Bool :=
  desvio && !necesarioPorFuerzaMayor

/-- Art. 831: la responsabilidad va desde que las mercaderías quedan a su disposición "y concluye
con la entrega en el lugar señalado." -/
def enResponsabilidadDelPorteador (disposicion entrega momento : Nat) : Bool :=
  decide (disposicion ≤ momento) && decide (momento ≤ entrega)

/-- Art. 832: entrega "sin demora ni entorpecimiento alguno"; si no, responde de los perjuicios de
la demora. -/
def perjuiciosPorDemora (demoro : Bool) (perjuicios : Centavos) : Centavos :=
  if demoro then perjuicios else 0

inductive Paso where
  | notificar
  | pedirOrdenDeUso
  deriving Repr, DecidableEq

/-- Art. 833: el transportista notifica; "En caso de no tener respuesta alguna", pide a la
autoridad "la orden de uso de la mercancía para cubrir los valores adeudados". -/
def pasoSiNoHayQuienReciba (notifico huboRespuesta : Bool) : Option Paso :=
  if !notifico then some .notificar
  else if huboRespuesta then none
  else some .pedirOrdenDeUso

/-- Art. 834: "En caso de no contar con los equipos necesarios para la carga y descarga".
Art. 834: sin equipos de carga, "salvo pacto en contrario", los costos del retraso son del
generador, destinatario o consignatario. -/
def quienPagaElRetrasoPorEquipos (pactoEnContrario : Bool) : Option Carga :=
  if pactoEnContrario then none else some .generadorODestinatario

/-- Art. 835: la multa por retardo se deduce "sin necesidad de acreditar perjuicios" y "no exonera
al porteador de la obligación de indemnizar los perjuicios". -/
def totalPorRetardo (multa perjuiciosProbados : Centavos) : Centavos := multa + perjuiciosProbados

theorem multa_y_perjuicios_se_acumulan (m p : Centavos) : m ≤ totalPorRetardo m p :=
  Nat.le_add_right _ _

/-- Art. 838: el privilegio cesa si las mercaderías pasaron a tercero "después de transcurridos
veinte días desde la entrega" o si "dentro de los sesenta días siguientes a la entrega, el
porteador no hiciere uso de su derecho". La letra a se lee como traspaso tras el día veinte
(I-4312). Los días se cuentan desde la entrega. -/
def privilegioSubsiste (diaDelTraspaso diaDelEjercicio : Option Nat) (hoy : Nat) : Bool :=
  !(diaDelTraspaso.any (20 < ·)) &&
    match diaDelEjercicio with
    | some d => decide (d ≤ 60)
    | none => decide (hoy ≤ 60)

example : privilegioSubsiste (some 5) none 30 = true ∧
    privilegioSubsiste (some 21) none 30 = false ∧
    privilegioSubsiste none (some 100) 100 = false := by decide

theorem sin_ejercer_no_pasa_de_sesenta (hoy : Nat) (t : Option Nat)
    (h : privilegioSubsiste t none hoy = true) : hoy ≤ 60 := by
  simp [privilegioSubsiste] at h
  exact h.2

/-- Art. 839: la responsabilidad termina con la entrega-recepción; con señales de daño sin reclamo
"dentro del término de quince días siguientes a la recepción"; o sin entrega "durante tres meses
de prestado el servicio" por falta de pago del flete. La letra a) y la b) se traslapan
(I-4313). -/
def reclamoDeAveriaATiempo (cal : Calendario) (recepcion reclamo : Nat) : Bool :=
  enTermino cal 15 recepcion reclamo

def cesaPorFaltaDePago (mesesSinEntrega : Nat) (fletePagado : Bool) : Bool :=
  !fletePagado && decide (3 ≤ mesesSinEntrega)

/-- Art. 840: el artículo anterior es solo para la culpa; las responsabilidades por delito "solo
se extinguen por el vencimiento de los plazos que establece el Código Orgánico Integral Penal." -/
def seExtinguePorElArt839 (esDelito : Bool) : Bool := !esDelito

/-- Art. 841: para retirar, el consignatario entrega los documentos y "De ser el caso, pagar el
porte, los demorajes y los gastos". -/
def consignatarioPuedeRetirar (documentos : Bool) (debido pagado : Centavos) : Bool :=
  documentos && decide (debido ≤ pagado)

end LeyesEcuador.CodigoComercio.Transporte
