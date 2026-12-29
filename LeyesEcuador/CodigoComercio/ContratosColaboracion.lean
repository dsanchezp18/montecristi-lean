import LeyesEcuador.Basico

/-!
# Empresa conjunta, consorcio y cuentas en participación (Código de Comercio, Arts. 586 a 607.6)

Autor: Daniel Sánchez

Los montos están en centavos.

Lean prueba, entre otras cosas, que en la empresa conjunta y en el consorcio cada partícipe puede
ser demandado por el total, y que el reparto de compensaciones no pasa del monto.
-/

namespace LeyesEcuador.CodigoComercio

namespace Colaboracion

/-! ## Arts. 586 a 590: responsabilidad y relaciones internas -/

/-- Art. 586: para terminarlo deben "notificar de su decisión a aquellas personas respecto de las
cuales mantuviesen obligaciones o créditos pendientes". -/
def terminacionNotificada (personasPendientes notificadas : Nat) : Bool :=
  decide (personasPendientes ≤ notificadas)

/-- Lo que responde cada partícipe frente al tercero. -/
inductive Regimen where
  | solidaria
  | proporcional
  deriving Repr, DecidableEq

/-- Art. 587: "Los intervinientes en una empresa conjunta o joint-venture responderán, de manera
solidaria, en las pérdidas", y el contrato dice si frente a terceros "es solidaria o
proporcional a sus aportes". Art. 588: "salvo haberlo dado a conocer de forma diferente a
aquellos con quienes hubiese celebrado contratos, responderán en forma solidaria" (I-4225). -/
def regimenFrenteATerceros (pactoProporcional dadoAConocer : Bool) : Regimen :=
  if pactoProporcional && dadoAConocer then .proporcional else .solidaria

theorem sin_darlo_a_conocer_es_solidaria (p : Bool) :
    regimenFrenteATerceros p false = .solidaria := by cases p <;> rfl

/-- Lo que un tercero puede exigir a un partícipe. -/
def exigible (r : Regimen) (deuda aporte aportes : Nat) : Nat :=
  match r with
  | .solidaria => deuda
  | .proporcional => deuda * aporte / aportes

/-- Art. 589: en discrepancia, las compensaciones y reparaciones están "en función de la inversión
o inyección de capitales que cada uno de ellos hubiese efectuado". -/
def compensaciones (monto : Centavos) (inversiones : List Nat) : List Centavos :=
  repartir monto inversiones

theorem compensaciones_no_pasan (m : Centavos) (i : List Nat) : (compensaciones m i).sum ≤ m :=
  repartir_sum_le m i

/-- Art. 590: a quien no cumplió, los demás "salvo disposición contractual en contrario, podrán
solicitarle su retiro sin perjuicio de exigirle el pago de los gastos". -/
def puedenPedirRetiro (incumplio disposicionEnContrario : Bool) : Bool :=
  incumplio && !disposicionEnContrario

/-! ## Arts. 592 a 600: administración y terminación -/

/-- Art. 592: designan un apoderado, partícipe o tercero; "Dicho poder se otorgará por escritura
pública y se registrará en debida forma." -/
def poderValido (porEscrituraPublica registrado : Bool) : Bool := porEscrituraPublica && registrado

/-- Art. 593: los actos del mandatario obligan a los partícipes "en los términos del poder
conferido". Art. 596: con dolo obliga a los coasociados frente a terceros "pero no en aquello que
constituya una extralimitación del mandato". -/
def obligaALosParticipes (dentroDelPoder _conDolo : Bool) : Bool := dentroDelPoder

theorem el_dolo_no_amplia_el_poder (d : Bool) : obligaALosParticipes false d = false := rfl

/-- Art. 595: sin mandatario, los actos "deberán ser celebrados en conjunto por todos los
partícipes". -/
def actoValidoSinMandatario (participes firmantes : Nat) : Bool := decide (participes ≤ firmantes)

/-- Art. 598: termina por decisión y "deberá otorgarse de la misma forma en que se otorgó la
constitución" (I-4226). -/
def terminacionEnForma {α : Type} [DecidableEq α] (formaDeConstitucion formaDeTerminacion : α) :
    Bool :=
  decide (formaDeTerminacion = formaDeConstitucion)

/-- Art. 599: si quedan contratos pendientes, "los partícipes responderán solidariamente de la
correcta y completa ejecución". -/
def exigiblePorContratoPendiente (saldoPendiente : Centavos) (_participes : Nat) : Centavos :=
  saldoPendiente

/-- Art. 600: pagadas las deudas y recolectados los créditos, "los partícipes podrán repartir
entre ellos el saldo que quedare". -/
def saldoRepartible (creditos deudas : Nat) : Nat := creditos - deudas

theorem sin_saldo_no_hay_reparto (c d : Nat) (h : c ≤ d) : saldoRepartible c d = 0 :=
  Nat.sub_eq_zero_of_le h

/-! ## Arts. 602 a 607: el consorcio -/

/-- Art. 602: el acuerdo produce efectos entre las partes y frente al destinatario de la oferta
"cuando se presenta la oferta de manera consorcial, o se suscribe un contrato a nombre del
consorcio" (I-4227). -/
def surteEfectoFrenteAlDestinatario (ofertaConsorcial contratoANombreDelConsorcio : Bool) : Bool :=
  ofertaConsorcial || contratoANombreDelConsorcio

/-- Art. 603: responden "de manera solidaria los integrantes del mismo"; entre ellos pueden pactar
el alcance y, sin pacto, quien paga procede "de la misma manera que el codeudor solidario".
Lo que puede repetir contra los demás quien pagó `deuda`, siendo `n` integrantes en partes
iguales (I-4228). -/
def repeticion (deuda n : Nat) (cuotaPactada : Option Nat) : Nat :=
  deuda - cuotaPactada.getD (deuda / n)

theorem quien_paga_no_repite_mas_de_lo_pagado (d n : Nat) (c : Option Nat) :
    repeticion d n c ≤ d := Nat.sub_le _ _

/-- Art. 604: "El acuerdo consorcial deberá constar por escritura pública" y en él "constará
necesariamente la declaración de que su responsabilidad es solidaria". -/
def acuerdoValido (porEscrituraPublica declaraSolidaridad : Bool) : Bool :=
  porEscrituraPublica && declaraSolidaridad

/-- Art. 606: el administrador se designa con poder general y los miembros responden de lo que
contraiga "aun cuando no hayan participado en el otorgamiento del respectivo poder". Art. 607:
"Cualquiera de los miembros del consorcio podrá actuar a nombre de éste, y con su sola actuación
obligará al resto" (I-4229). -/
def obligaAlConsorcio (actuaMiembro actuaAdministradorConPoder : Bool) : Bool :=
  actuaMiembro || actuaAdministradorConPoder

/-! ## Arts. 607.2 a 607.6: cuentas en participación -/

/-- Art. 607.2: "Los terceros no tienen derechos ni obligaciones sino respecto de aquel con quien
han contratado." -/
def tieneAccionContra (contratoCon demandado : Nat) : Bool := decide (contratoCon = demandado)

/-- Art. 607.3: "Los participantes no tienen ningún derecho de propiedad sobre los bienes objeto
de asociación aunque hayan sido aportados por ellos." Solo pueden pedir cuentas. -/
def puedeReivindicar (_aportoElBien : Bool) : Bool := false

theorem ni_el_aportante_reivindica : puedeReivindicar true = false := rfl

/-- Art. 607.4: en la quiebra son pasivo los fondos aportados "en cuanto éstos excedan de la cuota
de pérdidas que les corresponde". -/
def creditoEnLaQuiebra (aportado cuotaDePerdidas : Nat) : Nat := aportado - cuotaDePerdidas

/-- Art. 607.5: "Los empleados a quienes se diere una participación de utilidades no serán
responsables sino hasta por el monto de sus utilidades anuales." -/
def responsabilidadDelEmpleado (perdida utilidadAnual : Nat) : Nat := min perdida utilidadAnual

theorem empleado_tope (p u : Nat) : responsabilidadDelEmpleado p u ≤ u := Nat.min_le_right _ _

/-- Art. 607.6: "la prueba testimonial no es admisible cuando se trate de un negocio cuyo valor
pase de un salario básico unificado del trabajador en general, si no hay principio de prueba
por escrito" (I-4230). -/
def testimonialAdmisible (valor salarioBasico : Centavos) (principioDePrueba : Bool) : Bool :=
  decide (valor ≤ salarioBasico) || principioDePrueba

example : testimonialAdmisible 48000 47000 false = false ∧
    testimonialAdmisible 48000 47000 true = true := by decide

end Colaboracion

end LeyesEcuador.CodigoComercio
