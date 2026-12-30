import LeyesEcuador.Basico

/-!
# Naves, armador y agente naviero (Código de Comercio, Arts. 847 a 894)

Autor: Daniel Sánchez

Los montos están en centavos, los plazos en días. Las toneladas son de registro bruto.

Lean prueba que la compensación del Art. 868 deja una sola de las dos deudas en pie.
-/

namespace LeyesEcuador.CodigoComercio.Maritimo

/-! ## Arts. 847 a 861: propiedad y copropiedad -/

/-- Art. 847: "Si la propiedad se ejerce sobre una nave mercante, el propietario debe tener
capacidad para ejercer el comercio." -/
def puedeSerPropietario (capacidadParaAdquirir mercante capacidadDeComercio : Bool) : Bool :=
  capacidadParaAdquirir && (!mercante || capacidadDeComercio)

inductive Forma where
  | escrituraPublicaYRegistro
  | escritoConFirmaReconocida
  deriving Repr, DecidableEq

/-- Art. 849: escritura pública e inscripción; "Para las naves menores de diez (10) toneladas de
registro bruto, tanto la transferencia como el establecimiento del gravamen, se harán por escrito
y la firma de los otorgantes será reconocida por notario público." -/
def formaDeEnajenar (toneladas : Nat) : Forma :=
  if toneladas < 10 then .escritoConFirmaReconocida else .escrituraPublicaYRegistro

example : formaDeEnajenar 9 = .escritoConFirmaReconocida ∧
    formaDeEnajenar 10 = .escrituraPublicaYRegistro := by decide

/-- Art. 850: "La transferencia del dominio y la constitución de derechos reales que puedan producir efecto en el Ecuador".
Art. 850: lo otorgado fuera produce efecto en el Ecuador con escrito, firmas reconocidas,
legalización diplomática "o por apostilla" e inscripción en la Capitanía. -/
def surteEfectoEnElEcuador (escrito firmasReconocidas legalizado apostillado inscrito : Bool) :
    Bool :=
  escrito && firmasReconocidas && (legalizado || apostillado) && inscrito

inductive Parte where
  | comprador
  | vendedor
  deriving Repr, DecidableEq

/-- Art. 851: vendida en viaje, los fletes del viaje son del comprador; si al venderse ya había
llegado, "los fletes pertenecerán al vendedor." Se puede pactar otra cosa. -/
def fletesPertenecenA (yaLlego : Bool) (pactado : Option Parte) : Parte :=
  pactado.getD (if yaLlego then .vendedor else .comprador)

/-- Art. 856: sin inscripción de la coparticipación, "responden frente a los terceros los
copartícipes solidariamente." -/
def solidariosFrenteATerceros (inscrito : Bool) : Bool := !inscrito

/-- Art. 857: se requiere "la unanimidad cuando la designación recaiga en una persona que no sea
uno de ellos." Si es copartícipe el texto no fija mayoría; se usa la de participaciones
(I-4314). -/
def designacionValida (esCopropietario : Bool) (aFavor total : Nat) : Bool :=
  if esCopropietario then decide (total < 2 * aFavor) else decide (aFavor = total)

/-- Art. 857: se deja sin efecto "por la simple mayoría tomada en base de sus respectivas
participaciones." -/
def revocacionValida (aFavor total : Nat) : Bool := decide (total < 2 * aFavor)

/-- Art. 858: las facultades especiales constan en documento "que debe ser inscrito en el registro
de naves" para tener efectos contra terceros. -/
def facultadOponible (inscrita : Bool) : Bool := inscrita

/-- Art. 859: los copropietarios responden solidaria y civilmente de lo que "expresamente han
instruido al capitán" y de las obligaciones sobre nave y expedición. -/
def respondenPorElCapitan (instruidoExpresamente obligacionDeLaExpedicion : Bool) : Bool :=
  instruidoExpresamente || obligacionDeLaExpedicion

/-- Art. 860: cada copropietario anticipa "en proporción de sus partes" los gastos, y responde en
la misma proporción. Art. 861: utilidades y pérdidas también, "salvo lo dispuesto en el contrato
de sociedad". -/
def cuotaPorPartes (monto : Nat) (partes : List Nat) : List Nat := repartir monto partes

theorem cuotas_no_pasan_del_monto (m : Nat) (p : List Nat) : (cuotaPorPartes m p).sum ≤ m :=
  repartir_sum_le m p

/-! ## Arts. 864 a 868: la responsabilidad del armador -/

/-- Art. 864: el armador responde "por las obligaciones contraídas por el capitán que conciernen a la
nave y a la expedición" y por los daños a terceros. Art. 865: no responde si el hecho es ajeno a la nave o expedición, si el reclamante fue
cómplice, si el capitán actuó "en su calidad de delegado de la autoridad pública" o en los casos
previstos. -/
def respondeElArmador (ajenoALaNave reclamanteComplice capitanComoAutoridad casoPrevisto : Bool) :
    Bool :=
  !(ajenoALaNave || reclamanteComplice || capitanComoAutoridad || casoPrevisto)

/-- Art. 866: el armador limita su responsabilidad "excepto cuando este Código o la ley se lo
prohíba expresamente." Art. 867: las limitaciones "no se aplican a las obligaciones que se
deriven de sus respectivas obligaciones laborales." -/
def puedeLimitar (prohibidoExpresamente laboral : Bool) : Bool :=
  !prohibidoExpresamente && !laboral

theorem lo_laboral_no_se_limita (p : Bool) : puedeLimitar p true = false := by
  simp [puedeLimitar]

/-- Art. 868: "se compensarán los respectivos créditos" del mismo hecho y el régimen se aplica
"a la diferencia que resultare." Saldo de cada lado. -/
def compensar (contraElArmador delArmador : Nat) : Nat × Nat :=
  (contraElArmador - delArmador, delArmador - contraElArmador)

theorem queda_una_sola (a b : Nat) : (compensar a b).1 = 0 ∨ (compensar a b).2 = 0 := by
  simp only [compensar]
  omega

/-! ## Arts. 878 a 894: bitácora y agente naviero -/

/-- Art. 878: el libro bitácora vale como instrumento público "siempre que las anotaciones en él
estampadas lleven la firma del oficial de guardia y estén autenticadas por el capitán", sin
espacios en blanco, enmiendas ni alteraciones. -/
def bitacoraHaceFePublica (firmaDelOficial autenticaElCapitan blancos enmiendas alteraciones :
    Bool) : Bool :=
  firmaDelOficial && autenticaElCapitan && !blancos && !enmiendas && !alteraciones

/-- Art. 884: el agente no responde por los actos del mandante, las operaciones de la nave,
accidentes, ni "por las pérdidas o mermas que sufran las mercancías cuando estén bajo la custodia
de la nave." Art. 893: sí responde ante la autoridad por su representado "en todo lo relacionado con
el pago de tasas e impuestos portuarios." -/
inductive Hecho where
  | actoDelMandante
  | operacionDeLaNave
  | accidenteOAbordaje
  | mermaEnCustodiaDeLaNave
  | tasasEImpuestosPortuarios
  | actoPropio
  deriving Repr, DecidableEq

def respondeElAgente : Hecho → Bool
  | .actoPropio | .tasasEImpuestosPortuarios => true
  | _ => false

/-- Art. 886: "Solo podrá desempeñarse como agente quien tenga matrícula de agencia naviera". -/
def puedeSerAgente (matricula : Bool) : Bool := matricula

/-- Art. 891: el agente hace llegar la notificación "dentro del plazo máximo de treinta días";
vencido, informa al juez el esfuerzo realizado y "se entenderá que los demandados han sido
debidamente notificados o citados". La demora del agente no está sancionada (I-4315). -/
def demandadoNotificado (recibidaPorElAgente hoy : Nat) (informoAlJuez : Bool) : Bool :=
  informoAlJuez && decide (recibidaPorElAgente + 30 < hoy)

/-- Art. 894: "En caso que no diere cumplimiento a esta obligación o proporcionare maliciosamente información falsa".
Art. 894: si no indica el domicilio del armador o da información falsa maliciosamente,
"responderá" personalmente de las obligaciones contraídas a nombre de su representado. -/
def respondePersonalmente (indicaDomicilio falsedadMaliciosa : Bool) : Bool :=
  !indicaDomicilio || falsedadMaliciosa

end LeyesEcuador.CodigoComercio.Maritimo
