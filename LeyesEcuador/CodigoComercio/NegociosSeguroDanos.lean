import LeyesEcuador.Basico

/-!
# Seguros de daños, incendio, responsabilidad civil y transporte (Código de Comercio, Arts. 731 a 765)

Autor: Daniel Sánchez

Los montos están en centavos.

Lean prueba el principio indemnizatorio del Art. 736 (nunca más que el valor, el perjuicio o la
suma asegurada) y que la regla proporcional del Art. 742 nunca paga más que el daño.
-/

namespace LeyesEcuador.CodigoComercio.Danos

/-! ## Arts. 731 a 739: interés e indemnización -/

/-- Art. 731: concurran los intereses que sean, la indemnización "no podrá exceder del valor total
de la cosa en el momento del siniestro." -/
def pagoPorLaCosa (indemnizaciones : List Nat) (valorDeLaCosa : Nat) : Nat :=
  min indemnizaciones.sum valorDeLaCosa

/-- Art. 732: "no están comprendidos dentro de los riesgos asumidos por el asegurador".
Art. 732: la pérdida "proveniente de vicio propio" no está entre los riesgos asumidos. -/
def cubiertaLaPerdida (vicioPropio : Bool) : Bool := !vicioPropio

/-- Art. 733: el interés existe desde que el asegurador asume el riesgo; "La desaparición del
interés lleva consigo la cesación o extinción automática del seguro." -/
def subsisteElSeguro (interesVigente : Bool) : Bool := interesVigente

structure Perdida where
  danioEmergente : Nat
  lucroCesante : Nat
  deriving Repr, DecidableEq

/-- Art. 735: el lucro cesante "deberá ser objeto de un acuerdo o disposición expresa; en ambos
casos descontando el valor del deducible, salvo acuerdo contrario de la partes." -/
def perjuicioIndemnizable (p : Perdida) (lucroPactado : Bool) (deducible : Nat)
    (deducibleExcluido : Bool) : Nat :=
  (p.danioEmergente + if lucroPactado then p.lucroCesante else 0) -
    (if deducibleExcluido then 0 else deducible)

/-- Art. 736: la indemnización no excede "del valor real del interés asegurado en el momento del
siniestro", ni del perjuicio, ni de la suma asegurada. -/
def indemnizacion (perjuicio valorReal sumaAsegurada : Nat) : Nat :=
  min perjuicio (min valorReal sumaAsegurada)

/-- Art. 735: el seguro de daños no enriquece. -/
theorem no_enriquece (p v s : Nat) :
    indemnizacion p v s ≤ p ∧ indemnizacion p v s ≤ v ∧ indemnizacion p v s ≤ s := by
  unfold indemnizacion
  omega

inductive FormaDePago where
  | dinero
  | reposicion
  | reparacion
  | reconstruccion
  deriving Repr, DecidableEq

inductive Parte where
  | asegurador
  | asegurado
  deriving Repr, DecidableEq

/-- Art. 737: "La indemnización es pagadera en dinero, o mediante la reposición".
Art. 737: en dinero, reposición, reparación o reconstrucción, "a opción del asegurador." -/
def quienElige (_f : FormaDePago) : Parte := .asegurador

/-- Art. 738: con exceso de seguro se devuelve "la prima correspondiente al importe del exceso y
por todo el periodo del seguro." -/
def primaADevolver (prima sumaAsegurada valorReal : Nat) : Nat :=
  prima * (sumaAsegurada - valorReal) / sumaAsegurada

example : primaADevolver (usd 100) (usd 1000) (usd 800) = usd 20 := by decide

/-- Art. 739: la cuota del asegurador en liquidación la soportan los demás "en proporción a la
cuantía de sus respectivos contratos, siempre que el asegurado haya actuado de buena fe." -/
def repartoDeLaCuotaInsolvente (cuota : Nat) (contratosDeLosDemas : List Nat)
    (buenaFe : Bool) : List Nat :=
  if buenaFe then repartir cuota contratosDeLosDemas else contratosDeLosDemas.map (fun _ => 0)

theorem no_se_cobra_mas_que_la_cuota (c : Nat) (l : List Nat) :
    (repartoDeLaCuotaInsolvente c l true).sum ≤ c := repartir_sum_le c l

/-! ## Arts. 740 a 747: subrogación, infraseguro, acreedores y transmisión -/

/-- Art. 740: el asegurador se subroga "hasta el monto de dicha indemnización" contra terceros
responsables. -/
def cobraPorSubrogacion (pagado deudaDelTercero : Nat) : Nat := min pagado deudaDelTercero

/-- Relación del causante del siniestro con el asegurado. -/
structure Causante where
  aseguradoRespondePorEl : Bool
  consanguinidad : Option Nat
  afinidad : Option Nat
  conyugeOConviviente : Bool
  deriving Repr, DecidableEq

/-- Art. 741: no hay subrogación contra quienes comprometen al asegurado, parientes "dentro del
cuarto grado de consanguinidad o segundo de afinidad", cónyuge o conviviente, salvo dolo o
"si está amparada por un contrato de seguro." -/
def puedeSubrogarse (c : Causante) (dolo asegurado : Bool) : Bool :=
  dolo || asegurado ||
    !(c.aseguradoRespondePorEl || c.consanguinidad.any (· ≤ 4) || c.afinidad.any (· ≤ 2) ||
      c.conyugeOConviviente)

example : puedeSubrogarse ⟨false, some 4, none, false⟩ false false = false ∧
    puedeSubrogarse ⟨false, some 5, none, false⟩ false false = true ∧
    puedeSubrogarse ⟨false, some 1, none, false⟩ true false = true := by decide

/-- Art. 742: con infraseguro se indemniza "a prorrata en proporción a la cantidad asegurada y la
que no lo está." Las partes pueden pactar que el asegurado no soporte pérdida sino sobre la suma
asegurada. El reajuste y devolución de prima que ordena no se calcula (I-4317). -/
def reglaProporcional (danio sumaAsegurada valorReal : Nat) (primerRiesgo : Bool) : Nat :=
  if primerRiesgo then min danio sumaAsegurada
  else if sumaAsegurada < valorReal then danio * sumaAsegurada / valorReal
  else danio

theorem nunca_mas_que_el_danio (d s v : Nat) (p : Bool) : reglaProporcional d s v p ≤ d := by
  unfold reglaProporcional
  split
  · exact Nat.min_le_left _ _
  · split
    · rename_i h
      exact Nat.div_le_of_le_mul
        (by rw [Nat.mul_comm v]; exact Nat.mul_le_mul_left d (Nat.le_of_lt h))
    · exact Nat.le_refl _

example : reglaProporcional (usd 400) (usd 500) (usd 1000) false = usd 200 ∧
    reglaProporcional (usd 400) (usd 500) (usd 1000) true = usd 400 := by decide

/-- Art. 743: ejecutada la cosa gravada, el acreedor puede pedir que se pague al asegurado solo
"la parte que exceda al valor de los créditos". Antes de la notificación judicial, "son válidos
los pagos hechos al asegurado". -/
def pagoAlAsegurado (indemnizacion credito : Nat) (acreedorLoPidio notificado : Bool) :
    Nat :=
  if acreedorLoPidio && notificado then indemnizacion - credito else indemnizacion

inductive Transmision where
  | universal
  | singular (conservaInteres aseguradorPrefiereTerminar : Bool)
  deriving Repr, DecidableEq

/-- Art. 744: la transmisión universal "deja subsistente el contrato a nombre del adquirente".
Art. 745: la singular lo extingue, "a menos que subsista un interés asegurable en cabeza del
asegurado" y el asegurador no prefiera terminarlo. -/
def subsisteTrasLaTransmision : Transmision → Bool
  | .universal => true
  | .singular conserva termina => conserva && !termina

/-- Art. 745: si el asegurador prefiere terminarlo, devuelve "la prima en proporción al tiempo no
corrido." -/
def devolucionPorTransmision (prima diasNoCorridos vigencia : Nat) : Nat :=
  prima * min diasNoCorridos vigencia / vigencia

/-- Art. 747: "no le está permitido el abandono de las cosas aseguradas, con ocasión de un
siniestro, salvo acuerdo entre las partes contratantes." -/
def puedeAbandonar (acuerdo : Bool) : Bool := acuerdo

/-- Art. 748: el deducible "siempre será por cuenta del asegurado, ha de superarse para que se
pague una reclamación". Se paga el exceso (I-4307). -/
def pagoSobreDeducible (reclamacion deducible : Nat) : Nat := reclamacion - deducible

theorem bajo_el_deducible_nada (r d : Nat) (h : r ≤ d) : pagoSobreDeducible r d = 0 :=
  Nat.sub_eq_zero_of_le h

/-! ## Arts. 749 y 751: incendio -/

inductive CausaDelDanio where
  | llamas
  | combustion
  | humoDelIncendio
  | rayo
  | medidasContraLaPropagacion
  | terremotoOErupcion
  deriving Repr, DecidableEq

/-- Art. 751: "El asegurador no responde de las pérdidas o daños que sean ocasionados".
Art. 749: cubre el incendio, "por llamas, por simple combustión, por humo del mismo incendio o
por rayo", y las medidas para evitar la propagación. Art. 751: no responde por terremoto, erupción
u otra convulsión, "salvo pacto en contrario." -/
def cubreElIncendio (pactoDeTerremoto : Bool) : CausaDelDanio → Bool
  | .terremotoOErupcion => pactoDeTerremoto
  | _ => true

/-! ## Arts. 752 a 757: responsabilidad civil -/

/-- Art. 752: paga las indemnizaciones que deba el asegurado "dentro de los límites fijados en el
contrato"; "Son asegurables la responsabilidad contractual y la extracontractual, al igual que la
culpa grave." -/
def pagoAlTercero (debido limite : Nat) (dolo : Bool) : Nat :=
  if dolo then 0 else min debido limite

/-- Art. 753: "Salvo pacto en contrario", los gastos de defensa son del asegurador "dentro de los
límites de la cobertura" (I-4609), salvo dolo o exclusión, o si el asegurado
rechaza sus abogados; si la condena excede el límite, "éste sólo responderá por los gastos del
proceso en proporción a la cuota que le corresponda en la indemnización." -/
def defensaACargoDelAsegurador (gastos condena limite : Nat) (pactoEnContrario dolo excluido
    abogadosPropios : Bool) : Nat :=
  if pactoEnContrario || dolo || excluido || abogadosPropios then 0
  else if limite < condena then min limite (gastos * limite / condena)
  else min limite gastos

example : defensaACargoDelAsegurador (usd 100) (usd 2000) (usd 1000) false false false
      false = usd 50 ∧
    defensaACargoDelAsegurador (usd 100) (usd 900) (usd 1000) false false false
      false = usd 100 ∧
    defensaACargoDelAsegurador (usd 5000) 0 (usd 1000) false false false false = usd 1000 := by
  decide

/-- Art. 754: nulo de nulidad relativa si al contratar "el asegurado no sea legalmente hábil para
ejercer la profesión." -/
def nuloPorInhabilidad (habil : Bool) : Bool := !habil

inductive EstadoProfesional where
  | habil
  | suspendido
  | inhabilitado
  deriving Repr, DecidableEq

inductive EstadoDelSeguro where
  | vigente
  | suspendido
  | terminado
  deriving Repr, DecidableEq

/-- Art. 755: el seguro profesional "terminará cuando el asegurado sea legalmente inhabilitado" y
"se puede suspender, en tanto el profesional contratante esté suspendido." La suspensión es
facultativa. -/
def estadoDelSeguroProfesional (p : EstadoProfesional) (seDecideSuspender : Bool) :
    EstadoDelSeguro :=
  match p with
  | .inhabilitado => .terminado
  | .suspendido => if seDecideSuspender then .suspendido else .vigente
  | .habil => .vigente

/-- Art. 756: reconocer responsabilidad "sin previa y expresa aprobación del asegurador" hace
perder la indemnización; no rige si es "compelido a declarar judicialmente bajo juramento". -/
def pierdePorReconocer (reconoce aprobacionExpresa bajoJuramentoCompelido : Bool) : Bool :=
  reconoce && !aprobacionExpresa && !bajoJuramentoCompelido

/-- Art. 757: el tercero "carece, en tal virtud, de acción directa y exclusiva contra el
asegurador", pero puede demandar al asegurado y en la misma demanda pedir que se cuente con la
compañía. -/
def terceroPuedeContarConLaAseguradora (demandaAlAsegurado enLaMismaDemanda : Bool) : Bool :=
  demandaAlAsegurado && enLaMismaDemanda

/-! ## Arts. 759 a 765: transporte -/

structure PolizaDeTransporte where
  mercaderiaYEmpaque : Bool
  formaMedioYLugar : Bool
  transportaDinero : Bool
  seguridadesDelDinero : Bool
  modalidad : Bool
  deriving Repr, DecidableEq

/-- Art. 759: la póliza contiene además la mercadería, la forma y medio de transporte, la
modalidad y, "Si se transporta dinero, las características del vehículo, sus seguridades y
guardianes y los máximos montos permitidos en un solo viaje." -/
def polizaCompleta (p : PolizaDeTransporte) : Bool :=
  p.mercaderiaYEmpaque && p.formaMedioYLugar && p.modalidad &&
    (!p.transportaDinero || p.seguridadesDelDinero)

/-- Art. 760: la responsabilidad va desde que las mercancías "quedan a disposición del porteador y
concluye con la llegada de aquellas al destino indicado en la póliza." -/
def enTrayecto (entregaAlPorteador llegada momento : Nat) : Bool :=
  decide (entregaAlPorteador ≤ momento) && decide (momento ≤ llegada)

/-- Art. 761: "El asegurador gana la prima desde el momento en que los riesgos empiezan a correr
por su cuenta." -/
def primaGanada (prima : Nat) (riesgosCorren : Bool) : Nat :=
  if riesgosCorren then prima else 0

/-- Art. 763: "El seguro de transporte comprende todos los riesgos inherentes al transporte".
Art. 762: responde de los daños "causados por culpa o dolo de los encargados de la recepción,
transporte o entrega". Art. 763: no por el "transcurso del tiempo" ni lo excluido. -/
def respondeEnTransporte (porElTiempo excluido : Bool) : Bool := !porElTiempo && !excluido

/-- Art. 764: al costo en destino se puede añadir "un porcentaje adicional por concepto de lucro
cesante." -/
def montoAsegurableEnDestino (costoEnDestino : Nat) (porcentajeAdicional : Nat) : Nat :=
  costoEnDestino + porcentaje porcentajeAdicional costoEnDestino

/-- Art. 765: contrata el propietario y "todos aquellos que tengan responsabilidad en su
conservación", expresando cuál es el interés. -/
def puedeContratarTransporte (propietario respondeDeLaConservacion expresaElInteres : Bool) :
    Bool :=
  propietario || (respondeDeLaConservacion && expresaElInteres)

end LeyesEcuador.CodigoComercio.Danos
