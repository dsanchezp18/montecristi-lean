import LeyesEcuador.Basico

/-!
# El transporte aéreo de pasajeros y cosas (Código de Comercio, Arts. 1220 a 1253)

Autor: Daniel Sánchez

Los plazos están en días de calendario y los montos en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Aereo

/-- Art. 1220: con varios porteadores es último "al que realice la etapa final del transporte
consignado", y si el viaje termina antes, "al transportador de esta etapa". Las etapas se numeran
desde 1. -/
def ultimoPorteador (etapasDelContrato : Nat) (terminoEn : Option Nat) : Nat :=
  min (terminoEn.getD etapasDelContrato) etapasDelContrato

example : ultimoPorteador 3 none = 3 ∧ ultimoPorteador 3 (some 2) = 2 := by decide

/-- Puntos de una ruta aérea. -/
structure Ruta where
  estadoDePartida : Nat
  estadoDeDestino : Nat
  aterrizajePrevistoEnOtroEstado : Bool
  matriculaExtranjera : Bool
  deriving Repr, DecidableEq

/-- Código del Ecuador en `Ruta`. -/
def ecuador : Nat := 0

/-- Art. 1222: es interno el transporte en que partida y destino "estén situados dentro del
territorio nacional", y no lo pierde porque un caso fortuito obligue a un "aterrizaje imprevisto en
territorio extranjero". Con escala prevista en otro Estado es internacional por el Art.
1223, letra b) (I-4625). -/
def esInterno (r : Ruta) : Bool :=
  r.estadoDePartida == ecuador && r.estadoDeDestino == ecuador &&
    !r.aterrizajePrevistoEnOtroEstado

/-- Art. 1223: es internacional si "El lugar de partida y el de destino estén situados en
territorio de dos estados diferentes", si hay aterrizajes previstos en otro Estado, o si "La
aeronave se encuentra matriculada en otro estado". Las tres letras se leen como alternativas
(I-4509). -/
def esInternacional (r : Ruta) : Bool :=
  r.estadoDePartida != r.estadoDeDestino || r.aterrizajePrevistoEnOtroEstado ||
    r.matriculaExtranjera

/-- Un Quito-Guayaquil en avión de matrícula extranjera es interno por el Art. 1222 e
internacional por el Art. 1223. -/
example : esInterno ⟨0, 0, false, true⟩ = true ∧ esInternacional ⟨0, 0, false, true⟩ = true := by
  decide

/-- Art. 1224: en transporte internacional no puede embarcar pasajeros sin autorización "para
desembarcar en el lugar de destino y en las escalas previstas, cuando el país donde se efectúe la
escala exija visa de tránsito". La visa se exige donde el país la pide (I-4510). -/
def puedeEmbarcar (autorizadoEnDestino escalaExigeVisa tieneVisaDeTransito : Bool) : Bool :=
  autorizadoEnDestino && (!escalaExigeVisa || tieneVisaDeTransito)

/-! ## Arts. 1226 a 1238: boleto y equipaje -/

/-- Art. 1226: el boleto "incluirá" número, lugar y fecha, nombres, puntos del viaje, tarifa, fecha
y hora, y peso o piezas del equipaje.
Art. 1226: "el transportador tiene la obligación de expedir por cualquier medio físico o
electrónico un boleto de pasaje". -/
structure Boleto where
  numeroLugarYFecha : Bool
  nombres : Bool
  puntosYEscalas : Bool
  tarifaEImpuestos : Bool
  fechaYHoraDelViaje : Bool
  equipajePermitido : Bool
  deriving Repr, DecidableEq

def boletoCompleto (b : Boleto) : Bool :=
  b.numeroLugarYFecha && b.nombres && b.puntosYEscalas && b.tarifaEImpuestos &&
    b.fechaYHoraDelViaje && b.equipajePermitido

inductive DocumentoAereo where
  | boleto
  | talonDeEquipaje
  | cartaDePorte
  deriving Repr, DecidableEq

/-- Art. 1228: si no hay contrato expreso, boleto o prueba, se considera que hay contrato "sin que
el transportador pueda ampararse en las disposiciones que excluyan o limiten su responsabilidad".
Art. 1238: lo mismo si acepta equipaje sin talón o con uno incompleto. Art. 1241: lo mismo si la
carta de porte omite indicaciones.
Art. 1238: "se admitirá la existencia del contrato con todas las responsabilidades y obligaciones
a cargo del transportador". Art. 1241: "sin que éste pueda ampararse en las estipulaciones que
excluyan o limiten su responsabilidad". El boleto incompleto no quita el límite. -/
def puedeLimitarSuResponsabilidad (d : DocumentoAereo) (emitido completo : Bool) : Bool :=
  match d with
  | .boleto => emitido
  | _ => emitido && completo

/-- Art. 1229: suspendido o retardado el viaje por fuerza mayor, queda liberado "devolviendo el
precio que el pasajero pagó por el boleto". Si se interrumpe ya iniciado, debe completar el
transporte "salvo que los pasajeros opten por el reembolso de la parte proporcional al trayecto no
recorrido". Art. 1230: si no se realiza, "habrá derecho a la devolución del precio". -/
def reembolso (precio : Centavos) (iniciado : Bool) (recorrido total : Nat) : Centavos :=
  if iniciado then precio * (total - recorrido) / total else precio

theorem reembolso_hasta_el_precio (p : Centavos) (i : Bool) (r t : Nat) :
    reembolso p i r t ≤ p := by
  unfold reembolso
  split
  · exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm t p]; exact Nat.mul_le_mul_left p (Nat.sub_le t r))
  · exact Nat.le_refl p

example : reembolso (usd 300) true 1 4 = usd 225 := by decide

/-- Art. 1232: en la interrupción imputable al transportador, este paga "la manutención y
alojamiento" y ofrece: -/
inductive Opcion where
  | reembolsoProporcional
  | continuarConLaDemora
  | continuarConOtroTransportador
  | retornarConReembolsoTotal
  deriving Repr, DecidableEq

/-- Art. 1232: la letra a) devuelve "el importe proporcional del viaje no realizado" y la d), el
retorno "con reembolso del precio del pasaje". -/
def devolucionPorOpcion (precio : Centavos) (recorrido total : Nat) : Opcion → Centavos
  | .reembolsoProporcional => reembolso precio true recorrido total
  | .retornarConReembolsoTotal => precio
  | _ => 0

/-- Art. 1236: el talón "debe contener" número de boleto, lugar y fecha, peso y cantidad, valor
declarado "si lo hubiere" y la indicación de entrega contra talón.
Art. 1236: "Número del boleto del pasaje correspondiente". -/
def talonCompleto (boleto lugarYFecha pesoYCantidad hayValorDeclarado valor indicacion : Bool) :
    Bool :=
  boleto && lugarYFecha && pesoYCantidad && (!hayValorDeclarado || valor) && indicacion

/-- Art. 1237: "La recepción del equipaje, sin protesta, implica la renuncia a toda reclamación
posterior", salvo lo de los convenios internacionales. El plazo de protesta es el del Art. 1308
(I-4512). -/
def renunciaPorRecibir (protesto hayDerechoPorConvenio : Bool) : Bool :=
  !protesto && !hayDerechoPorConvenio

/-! ## Arts. 1239 a 1251: la carga -/

/-- Art. 1239: la carta de porte va "en tres ejemplares así: uno para el transportador, uno para el
destinatario; y otro para el remitente". -/
def ejemplares : List String := ["transportador", "destinatario", "remitente"]

/-- Art. 1240: la carta de porte "debe contener las siguientes especificaciones mínimas". -/
structure CartaDePorte where
  lugarYFecha : Bool
  partidaYDestino : Bool
  partes : Bool
  embalajeYBultos : Bool
  pesoYDimensiones : Bool
  estadoAparente : Bool
  precio : Bool
  /-- El valor declarado, "si lo hubiere", está consignado. -/
  valorDeclarado : Bool
  documentos : Bool
  /-- El plazo y la ruta, si se convinieron, están. -/
  plazoYRuta : Bool
  deriving Repr, DecidableEq

def cartaCompleta (c : CartaDePorte) : Bool :=
  c.lugarYFecha && c.partidaYDestino && c.partes && c.embalajeYBultos && c.pesoYDimensiones &&
    c.estadoAparente && c.precio && c.valorDeclarado && c.documentos && c.plazoYRuta

/-- Art. 1246: no hay responsabilidad por la suspensión o el retraso por "casos fortuitos o de
fuerza mayor debidamente comprobados o a razones meteorológicas que afecten la seguridad del
vuelo". Art. 1302: responde del retardo "salvo casos fortuitos o de fuerza mayor, debidamente
comprobado". Art. 1304: también se exonera si tomó todas las medidas o le fue imposible tomarlas. -/
def respondePorRetraso (retraso fuerzaMayorComprobada meteorologiaDeSeguridad
    medidasOImposibilidad : Bool) : Bool :=
  retraso && !fuerzaMayorComprobada && !meteorologiaDeSeguridad && !medidasOImposibilidad

/-- Art. 1247: las cosas se consideran perdidas "cuando transcurra el tiempo que la autoridad
rectora en materia aeronáutica lo establezca, sin que se hubiere efectuado la entrega". -/
def seConsideraPerdida (entregada : Bool) (dias fijadosPorLaAutoridad : Nat) : Bool :=
  !entregada && decide (fijadosPorLaAutoridad < dias)

/-- Art. 1248: responde de pérdida, avería o retardo "a menos que sean consecuencia exclusiva de la
naturaleza o vicios propios de tales objetos", y de las pérdidas por "echazón necesaria". -/
def respondePorLaCosa (soloVicioPropio echazon : Bool) : Bool := echazon || !soloVicioPropio

/-- Art. 1249: si no puede entregar, es depositario "durante el período de un mes" y puede
subastar; en cosas perecederas el plazo "podrá ser reducido". El mes se cuenta como 30 días
(I-4513). -/
def puedeSubastar (diasEnDeposito : Nat) (plazoReducidoPorPerecedero : Option Nat) : Bool :=
  decide (plazoReducidoPorPerecedero.getD 30 ≤ diasEnDeposito)

/-- Art. 1249: tras resarcirse de los gastos, queda "el sobrante a disposición de quienes tuvieren
derecho a él". -/
def sobranteDeSubasta (producto gastos : Centavos) : Centavos := producto - gastos

/-- Art. 1251: ante la protesta, la reclamación se formaliza "en el plazo de ocho días", o "quedará
extinguida la responsabilidad del transportador". El Art. 1308 da siete, catorce y veintiún días
(I-4512). La falta de protesta la resuelve el Art. 1307. -/
def subsisteLaResponsabilidad (protesto : Bool) (diasHastaLaReclamacion : Nat) : Bool :=
  !protesto || decide (diasHastaLaReclamacion ≤ 8)

/-- Art. 1251: recibir sin protesto "constituirá presunción de que éstas han sido entregadas en buen
estado". -/
def presumeBuenEstado (protesto : Bool) : Bool := !protesto

end LeyesEcuador.CodigoComercio.Aereo
