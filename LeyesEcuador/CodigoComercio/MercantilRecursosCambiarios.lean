import LeyesEcuador.Basico
import LeyesEcuador.CodigoComercio.MercantilVencimientoPago

/-!
# Los recursos por falta de aceptación o de pago (Código de Comercio, Arts. 160 a 168 y 170 a 173)

Autor: Daniel Sánchez

Quién responde ante quién, cuándo se puede demandar antes del vencimiento, el protesto y sus
avisos, lo que se cobra y cómo se pierde la acción. La copia es la de la última reforma del
13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

open COGEP (Calendario)

/-! ## Arts. 160, 161 y 165: contra quién -/

inductive Firmante where
  | aceptante
  | avalistaDelAceptante
  | girador
  | endosante
  | otroAvalista
  deriving Repr, DecidableEq

inductive AccionCambiaria where
  | directa
  | deRegreso
  deriving Repr, DecidableEq

/-- Art. 160: "La acción cambiaria es directa o de regreso; directa contra el aceptante y sus
avalistas; de regreso contra todo otro obligado." -/
def accionContra : Firmante → AccionCambiaria
  | .aceptante | .avalistaDelAceptante => .directa
  | _ => .deRegreso

example : accionContra .avalistaDelAceptante = .directa := rfl
example : accionContra .girador = .deRegreso := rfl

/-- Lo que habilita el recurso antes del vencimiento. -/
structure SituacionAntesDelVencimiento where
  aceptacionRehusada : Bool
  giradoEnQuiebraOInsolvencia : Bool
  giradoSuspendioPagos : Bool
  embargoInfructuoso : Bool
  concursoPreventivo : Bool
  insolvenciaNotoria : Bool
  giradorEnQuiebra : Bool
  letraNoSujetaAAceptacion : Bool
  deriving Repr, DecidableEq

/-- Art. 161: se ejercen las acciones antes del vencimiento "Si se hubiere rehusado la aceptación",
en los casos de quiebra, insolvencia, suspensión de pagos, embargo infructuoso o concurso del girado y
"En los casos de quiebra del girador de una letra no sujeta al requisito de aceptación." -/
def recursoAnticipado (s : SituacionAntesDelVencimiento) : Bool :=
  s.aceptacionRehusada || s.giradoEnQuiebraOInsolvencia || s.giradoSuspendioPagos ||
    s.embargoInfructuoso || s.concursoPreventivo || s.insolvenciaNotoria ||
    (s.giradorEnQuiebra && s.letraNoSujetaAAceptacion)

/-- Art. 161: el portador puede accionar "En la fecha del vencimiento si el pago no se hubiere
efectuado." Si vence en día no laborable, desde el siguiente hábil (Art. 181). -/
def puedeEjercerAccion (cal : Calendario) (dia vencimiento : Nat) (pagado : Bool)
    (s : SituacionAntesDelVencimiento) : Bool :=
  !pagado && (decide (primerDiaHabilDesde cal 30 vencimiento ≤ dia) || recursoAnticipado s)

example : puedeEjercerAccion (COGEP.semanaHabil []) 5 10 false
    ⟨false, false, false, false, false, false, true, false⟩ = false := by decide
example : puedeEjercerAccion (COGEP.semanaHabil []) 5 10 false
    ⟨true, false, false, false, false, false, false, false⟩ = true := by decide

/-- Art. 162: en quiebra, insolvencia, suspensión de pagos, embargo infructuoso o concurso del girado,
"el portador no podrá ejercer sus recursos sino después de haber presentado la letra al girado para
su pago y después de hecho el protesto." La salvedad de las acciones
contra otros obligados se lee solo del concurso preventivo (I-4622). -/
def recursoPorInsolvenciaDelGirado (presentadaAlPago protestada : Bool) : Bool :=
  presentadaAlPago && protestada

example : recursoPorInsolvenciaDelGirado true false = false := by decide

/-- Art. 165: girador, aceptante, endosantes y avalistas son garantes solidarios; el portador procede
contra ellos "individual o colectivamente, sin estar obligado a observar el orden en el que se hayan
comprometido." El demandado previo no impide demandar a otros. -/
def puedeDemandar (obligadoSolidario _yaSeDemandoAOtro _posteriorAlDemandado : Bool) : Bool :=
  obligadoSolidario

theorem el_orden_no_importa (o a b : Bool) : puedeDemandar o a b = puedeDemandar o false false := rfl

/-! ## Arts. 162 a 164: el protesto y los avisos -/

/-- Art. 162: "El protesto por falta de pago deberá hacerse el día del vencimiento de la letra de
cambio, y si éste recae en un día feriado o no laborable, se prorrogará el plazo hasta el primer día
hábil siguiente." -/
def diaDelProtestoPorFaltaDePago (cal : Calendario) (vencimiento : Nat) : Nat :=
  primerDiaHabilDesde cal 30 vencimiento

/-- Art. 162: el protesto por falta de aceptación se hace en los plazos de presentación; si la primera
presentación fue el último día y se pide una segunda, "el protesto podrá efectuarse al día
siguiente." Ambos días se corren al hábil (Art. 181). -/
def ultimoDiaDelProtestoPorAceptacion (cal : Calendario) (ultimoDiaDePresentacion primera : Nat)
    (pideSegunda : Bool) : Nat :=
  let ultimo := primerDiaHabilDesde cal 30 ultimoDiaDePresentacion
  if pideSegunda && primera == ultimo then primerDiaHabilDesde cal 30 (ultimo + 1) else ultimo

/-- Art. 162: "El protesto por falta de aceptación dispensa de la presentación al pago y del protesto
por falta de pago." -/
def exigeProtestoPorFaltaDePago (protestoPorAceptacion : Bool) : Bool := !protestoPorAceptacion

example : ultimoDiaDelProtestoPorAceptacion (COGEP.semanaHabil []) 10 10 true = 11 := by decide
example : ultimoDiaDelProtestoPorAceptacion (COGEP.semanaHabil []) 10 9 true = 10 := by decide

/-- Art. 163: el portador avisa a su endosante y al girador "dentro de los cuatro días hábiles que
siguen al del protesto o al de la presentación en el caso de la cláusula de devolución sin gastos."
Cada endosante "deberá, en el término de dos días, notificar a su endosante el aviso". Se cuentan
días hábiles (I-4012). -/
def avisoATiempo (cal : Calendario) (esPortador : Bool) (desde dia : Nat) : Bool :=
  COGEP.enTermino cal (if esPortador then 4 else 2) desde dia

/-- Art. 163: quien no avisa no pierde sus derechos, pero responde de los daños "sin que la
responsabilidad pueda superar el importe de la letra de cambio." -/
def daniosPorNoAvisar (danio importe : Centavos) : Centavos := min danio importe

theorem los_danios_no_pasan_del_importe (d i : Centavos) : daniosPorNoAvisar d i ≤ i := by
  simp only [daniosPorNoAvisar]
  exact Nat.min_le_right _ _

/-- Lunes protesto (día 0): el portador avisa hasta el viernes (día 4). -/
example : avisoATiempo (COGEP.semanaHabil []) true 0 4 = true := by decide
example : avisoATiempo (COGEP.semanaHabil []) true 0 7 = false := by decide

inductive EmisorDeLaDispensa where
  | girador
  | endosante
  deriving Repr, DecidableEq

/-- Art. 164: la cláusula sin protesto del girador "surte efectos para todos los firmantes. Si a pesar
de esta cláusula, el portador hiciere levantar el protesto, los gastos correrán de su cuenta. Cuando
la cláusula emane de un endosante, los gastos del protesto, si éste se efectuare, podrán ser cobrados
a todos los signatarios." -/
def cobraLosGastosDeProtesto (e : EmisorDeLaDispensa) : Bool := e == .endosante

/-- Art. 164: la cláusula no exime de presentar la letra ni de dar los avisos. -/
def debePresentarYAvisar (_conDispensa : Bool) : Bool := true

/-! ## Arts. 166 a 168: lo que se reclama -/

/-- Art. 166 d): la comisión, "a falta de convenio, será un sexto por ciento del principal de la letra
de cambio y no podrá en ningún caso pasar de esa cuota." -/
def comisionCambiaria (principal : Centavos) (convenida : Option Centavos) : Centavos :=
  min (convenida.getD (principal / 600)) (principal / 600)

theorem la_comision_no_pasa_de_la_cuota (p : Centavos) (c : Option Centavos) :
    comisionCambiaria p c ≤ p / 600 := by
  simp only [comisionCambiaria]
  exact Nat.min_le_right _ _

example : comisionCambiaria (usd 6000) none = usd 10 := by decide
example : comisionCambiaria (usd 6000) (some (usd 30)) = usd 10 := by decide

/-- Art. 166: el portador reclama el importe, los intereses, el recargo de mora, los gastos y la
comisión; "Si el recurso se ejerce antes del vencimiento, se deducirá un descuento sobre el importe
de la letra." -/
def totalDelRecurso (importe intereses mora gastos descuento : Centavos)
    (antesDelVencimiento : Bool) (comision : Option Centavos) : Centavos :=
  importe + intereses + mora + gastos + comisionCambiaria importe comision -
    (if antesDelVencimiento then descuento else 0)

theorem antes_del_vencimiento_no_se_cobra_mas (i n m g d : Centavos) (c : Option Centavos) :
    totalDelRecurso i n m g d true c ≤ totalDelRecurso i n m g d false c := by
  simp only [totalDelRecurso, ite_true, Bool.false_eq_true, ite_false, Nat.sub_zero]
  exact Nat.sub_le _ _

/-- Art. 167: quien reembolsó reclama a sus garantes la suma íntegra pagada, "Los intereses de esta
suma, calculados de conformidad con lo previsto en este Código para los títulos valores en general,
desde el día siguiente a su desembolso" y sus gastos. -/
def totalDelReembolsante (pagado intereses gastos : Centavos) : Centavos := pagado + intereses + gastos

def diaDesdeElQueCorrenLosIntereses (desembolso : Nat) : Nat := desembolso + 1

/-- Art. 168: "Todo endosante que hubiere reembolsado o pagado una letra de cambio, podrá testar su
endoso y los subsiguientes." La lista va en orden de endosos. -/
def endososTrasTestar (endosos : List Nat) (pagador : Nat) : List Nat :=
  endosos.takeWhile (· != pagador)

example : endososTrasTestar [1, 2, 3] 2 = [1] := by decide

/-! ## Art. 170: la resaca -/

/-- Art. 170: quien tiene un recurso puede, "salvo estipulación contraria, reembolsarse por medio de
una nueva letra (resaca), no domiciliada y girada a la vista contra uno de sus garantes". -/
def resacaValida (estipulacionContraria domiciliada aLaVista : Bool) : Bool :=
  !estipulacionContraria && !domiciliada && aLaVista

example : resacaValida false true true = false := by decide

/-! ## Arts. 171 a 173: cómo se pierden las acciones -/

/-- Lo que puede hacer responder a un obligado aunque el portador haya sido negligente. -/
structure CausasDeSubsistencia where
  giradorSinProvision : Bool
  seEnriquecioInjustamente : Bool
  aceptanteRecibioProvision : Bool
  deriving Repr, DecidableEq

/-- Art. 171: pasados los plazos, "el portador perderá sus derechos contra los endosantes, contra el
girador y contra los demás obligados, con excepción del aceptante." El avalista del aceptante sigue
obligado como él (I-4013). "Sin embargo, en caso de caducidad o prescripción subsistirá la acción
cambiaría contra el girador que no haya hecho provisión o contra un girador o un endosante que se
haya enriquecido injustamente". Esta es la regla de la caducidad. -/
def subsisteTrasCaducidad (f : Firmante) (c : CausasDeSubsistencia) : Bool :=
  match f with
  | .aceptante | .avalistaDelAceptante => true
  | .girador => c.giradorSinProvision || c.seEnriquecioInjustamente
  | .endosante => c.seEnriquecioInjustamente
  | .otroAvalista => false

example : subsisteTrasCaducidad .endosante ⟨true, false, false⟩ = false := by decide
example : subsisteTrasCaducidad .girador ⟨true, false, false⟩ = true := by decide

/-- Art. 171: prescrita la acción, subsiste además "contra el aceptante que hubiere recibido
provisión o se hubiere enriquecido injustamente". -/
def subsisteTrasPrescripcion (f : Firmante) (c : CausasDeSubsistencia) : Bool :=
  match f with
  | .aceptante | .avalistaDelAceptante => c.aceptanteRecibioProvision || c.seEnriquecioInjustamente
  | _ => subsisteTrasCaducidad f c

example : subsisteTrasPrescripcion .aceptante ⟨false, false, false⟩ = false := by decide

/-- Art. 171: con la estipulación de plazo de un endosante, "sólo el endosante podrá prevalecerse de
ella." El firmante 0 es quien la puso. -/
def puedeInvocarPlazoDelEndoso (firmante autor : Nat) : Bool := firmante == autor

/-- Art. 172: el obstáculo insuperable prorroga los plazos; "Si la fuerza mayor persistiere por más de
treinta días a partir del vencimiento, los recursos podrán ejercerse, sin necesidad de presentación ni
de levantar el protesto." A la vista o a cierto plazo de vista los treinta días corren desde el aviso
al endosante. -/
def diaDeInicioDeLosTreinta (aLaVistaOPlazoDeVista : Bool) (vencimiento aviso : Nat) : Nat :=
  if aLaVistaOPlazoDeVista then aviso else vencimiento

def recursoSinPresentacion (esFuerzaMayor : Bool) (inicio dia : Nat) : Bool :=
  esFuerzaMayor && decide (inicio + 30 < dia)

/-- Art. 172: "No se considerarán como constituyentes de fuerza mayor los hechos puramente
personales que atañen al portador o al que éste hubiere encargado de la presentación". -/
def esFuerzaMayorCambiaria (obstaculoInsuperable puramentePersonal : Bool) : Bool :=
  obstaculoInsuperable && !puramentePersonal

example : recursoSinPresentacion true 100 130 = false := by decide
example : recursoSinPresentacion true 100 131 = true := by decide

/-- Art. 172: quien cobra una letra perdida o destruida puede tener que dar "una garantía
satisfactoria en la forma, en el monto y en la calidad". El artículo anuncia requisitos que no
enumera (I-4014). En la acción judicial la garantía se ofrece siempre. -/
def puedeExigirseElPagoDeLaPerdida
    (porAccionJudicial obligadoPideGarantia garantiaOfrecida : Bool) : Bool :=
  garantiaOfrecida || (!porAccionJudicial && !obligadoPideGarantia)

/-- Art. 173: "En caso de caducidad de la acción cambiaría, subsistirá la acción por enriquecimiento
sin causa". -/
def subsisteAccionDeEnriquecimiento (caducoLaCambiaria huboEnriquecimiento : Bool) : Bool :=
  caducoLaCambiaria && huboEnriquecimiento

end LeyesEcuador.CodigoComercio
