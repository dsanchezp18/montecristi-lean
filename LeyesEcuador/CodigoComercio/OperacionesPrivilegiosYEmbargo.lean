import LeyesEcuador.Basico

/-!
# Privilegios marítimos, ejecución forzosa y embargo de naves (Código de Comercio, Arts. 914, 917 a 925, 927, 928, 932, 933, 935 y 936)

Autor: Daniel Sánchez

Los plazos se cuentan en días y los montos en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Privilegios (Arts. 914, 917 y 918) -/

inductive Transferencia where
  | cambioDePropietario
  | cambioDeRegistroOPabellon
  | ejecucionForzosa
  deriving Repr, DecidableEq

/-- Art. 914: los privilegios gravan la nave "sin necesidad de publicidad registral", y la siguen
"excepto en el caso de ejecución forzosa de la nave." -/
def privilegioSigueALaNave : Transferencia → Bool
  | .ejecucionForzosa => false
  | _ => true

/-- Art. 917: los privilegios "nacen y se extinguen con él", el crédito, y "no puede cederse el
rango de los privilegios marítimos." -/
def subsisteElPrivilegio (creditoVigente : Bool) : Bool := creditoVigente

/-- El rango es el del crédito según la ley: la cesión lo lleva consigo y nada más se traslada. -/
def rangoTrasLaCesion (rangoDelCredito _rangoPactado : Nat) : Nat := rangoDelCredito

theorem el_rango_no_se_pacta (r a b : Nat) : rangoTrasLaCesion r a = rangoTrasLaCesion r b := rfl

/-- Art. 918: esos acreedores "no podrán subrogarse en los derechos del propietario de la nave a la
indemnización debida en virtud de un contrato de seguro." -/
def privilegiadoCobraElSeguro : Bool := false

/-! ## Ejecución forzosa (Arts. 919 a 924) -/

/-- Art. 919: el juez notifica "por lo menos con treinta días de anticipación". -/
def notificacionOportuna (diaNotificacion diaEjecucion : Nat) : Bool :=
  decide (diaNotificacion + 30 ≤ diaEjecucion)

/-- Art. 920: si la fecha no podía fijarse, se notifican la fecha y el lugar efectivos cuando se
conozcan, "como mínimo siete días antes de la venta forzosa". -/
def avisoDeFechaEfectivaOportuno (diaAviso diaVenta : Nat) : Bool := decide (diaAviso + 7 ≤ diaVenta)

example : notificacionOportuna 1 31 = true ∧ notificacionOportuna 2 31 = false ∧
    avisoDeFechaEfectivaOportuno 24 31 = true := by decide

/-- Art. 921: las hipotecas, privilegios y cargas "quedarán sin efecto siempre que: a) En el momento
de la ejecución forzosa la nave se encuentre dentro de la jurisdicción nacional; y, b) La ejecución
forzosa se haya efectuado de conformidad con los requisitos previstos en la presente Ley." -/
def purgaLosGravamenes (naveEnJurisdiccion conformeALaLey : Bool) : Bool :=
  naveEnJurisdiccion && conformeALaLey

structure Reparto where
  costas : Nat
  acreedores : Nat
  propietario : Nat
  deriving Repr, DecidableEq

/-- Art. 922: las costas y gastos "se pagarán en primer lugar con el producto de la venta." y
"Satisfechos todos los acreedores presentes en el procedimiento, el saldo, si lo hubiere, se
entregará al propietario". -/
def repartirVenta (producto costas creditos : Nat) : Reparto :=
  ⟨min producto costas, min (producto - costas) creditos, producto - costas - creditos⟩

theorem el_reparto_agota_el_producto (p c d : Nat) :
    (repartirVenta p c d).costas + (repartirVenta p c d).acreedores +
      (repartirVenta p c d).propietario = p := by
  simp only [repartirVenta]; omega

example : repartirVenta 1000 100 700 = ⟨100, 700, 200⟩ ∧ repartirVenta 500 100 700 = ⟨100, 400, 0⟩ :=
  by decide

/-- Art. 923: en la venta de una nave varada o hundida removida por la autoridad, "los gastos se
pagarán en primer lugar con el producto de la venta antes que todos los demás créditos que están
garantizados con un privilegio marítimo sobre la nave." Devuelve lo pagado por remoción y lo que
queda a los privilegiados. -/
def pagarRemocion (producto remocion : Nat) : Nat × Nat :=
  (min producto remocion, producto - remocion)

theorem remocion_antes_que_privilegios (p r : Nat) (h : p ≤ r) : (pagarRemocion p r).2 = 0 := by
  simp only [pagarRemocion]; omega

/-- Art. 924: el registrador cancela los gravámenes inscritos, "salvo los que el comprador haya
tomado a su cargo". Cada gravamen dice si el comprador lo tomó. -/
def gravamenesQueSubsisten {α : Type} (gravamenes : List (α × Bool)) : List (α × Bool) :=
  gravamenes.filter (·.2)

theorem si_nada_asume_queda_libre {α : Type} (l : List α) :
    gravamenesQueSubsisten (l.map (fun g => (g, false))) = [] := by
  induction l <;> simp_all [gravamenesQueSubsisten]

/-! ## Retención del constructor y del reparador (Art. 925) -/

inductive Garantia where
  | privilegioMaritimo
  | hipoteca (inscripcion : Nat)
  deriving Repr, DecidableEq

/-- Art. 925: "los privilegios marítimos enumerados y las hipotecas navales inscritas en el registro
con anterioridad a la inscripción del derecho de retención, tendrán preferencia en el pago de los
créditos que garantizan." -/
def prefiereALaRetencion (inscripcionDeLaRetencion : Nat) : Garantia → Bool
  | .privilegioMaritimo => true
  | .hipoteca i => decide (i < inscripcionDeLaRetencion)

example : prefiereALaRetencion 10 (.hipoteca 9) = true ∧
    prefiereALaRetencion 10 (.hipoteca 11) = false := by decide

/-! ## Embargo preventivo (Arts. 927 a 936) -/

/-- Art. 927: "Solo se podrá embargar una nave o levantar su embargo por resolución judicial de un
juez competente." y "solamente se podrá embargar preventivamente una nave, solo en virtud de un
crédito marítimo". Art. 928: procede "aunque" el crédito deba someterse a jueces extranjeros, a
arbitraje o a la ley de otro Estado: una nave "podrá ser embargada preventivamente en Ecuador a
los efectos de obtener una garantía". -/
def procedeElEmbargo (resolucionDeJuez creditoMaritimo _jurisdiccionExtranjera : Bool) : Bool :=
  resolucionDeJuez && creditoMaritimo

theorem la_clausula_extranjera_no_impide (r c : Bool) :
    procedeElEmbargo r c true = procedeElEmbargo r c false := rfl

/-- Art. 932: la nave embargada "será liberada cuando se haya presentado garantía suficiente en
forma satisfactoria." Art. 933: a falta de acuerdo, la cuantía que fija el juez "no podrá exceder
del valor de la nave embargado." -/
def garantiaQueFijaElJuez (pedida valorDeLaNave : Nat) : Nat := min pedida valorDeLaNave

theorem garantia_no_excede_la_nave (p v : Nat) : garantiaQueFijaElJuez p v ≤ v :=
  Nat.min_le_right _ _

/-- Art. 935: el juez puede exigir contracautela para responder de los perjuicios, "en particular
pero no exclusivamente", "a) Por ser ilícito o no estar justificado el embargo; o, b) Por haberse
pedido y prestado una garantía excesiva." Las otras causas quedan abiertas. -/
def respondeQuienEmbargo (ilicitoOInjustificado garantiaExcesiva otraCausaAtribuible : Bool) : Bool :=
  ilicitoOInjustificado || garantiaExcesiva || otraCausaAtribuible

/-- Art. 936: se aplica "a toda nave nacional o extranjera que navegue dentro de la jurisdicción del
Ecuador." y no a las de guerra ni a las de un Estado destinadas "a un uso público no comercial." -/
def seAplicaElCapitulo (enJurisdiccion deGuerraOAuxiliar estatalDeUsoPublicoNoComercial : Bool) :
    Bool :=
  enJurisdiccion && !deGuerraOAuxiliar && !estatalDeUsoPublicoNoComercial

end LeyesEcuador.CodigoComercio.Operaciones
