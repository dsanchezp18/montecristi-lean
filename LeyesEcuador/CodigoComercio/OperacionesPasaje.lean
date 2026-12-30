import LeyesEcuador.Basico

/-!
# El contrato de pasaje (Código de Comercio, Arts. 1041 a 1053, 1055 a 1063, 1065 y 1066)

Autor: Daniel Sánchez

Los montos están en centavos. El salario básico unificado es un dato.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Período cubierto y documentos (Arts. 1041 y 1042) -/

inductive Cubierto where
  | pasajero
  | equipajeDeCamarote
  | otroEquipaje
  deriving Repr, DecidableEq

inductive Momento where
  | aBordoOEmbarcando
  | enTerminalOMuelle
  | bajoCargoDelTransportadorEnTierra
  deriving Repr, DecidableEq

/-- Art. 1041: el transporte "no comprende el período durante el cual el pasajero se encuentra en un
terminal", pero el equipaje de camarote sí, si el transportador se hizo cargo de él; el otro
equipaje, desde que se hizo cargo "en tierra o a bordo". -/
def cubre : Cubierto → Momento → Bool
  | .pasajero, .aBordoOEmbarcando => true
  | .pasajero, _ => false
  | .equipajeDeCamarote, .enTerminalOMuelle | .otroEquipaje, .enTerminalOMuelle => false
  | _, _ => true

/-- Art. 1042: debe entregar boleto y guía de equipaje; "La omisión de estas obligaciones impedirá
al transportador limitar su responsabilidad, tanto respecto de daños al pasajero como a su equipaje,
según sea el documento faltante." Art. 1062: no dar el formulario de reclamo priva además "del
derecho a limitar responsabilidad", que aquí se aplica al equipaje. -/
def puedeLimitarPorElPasajero (entregoBoleto : Bool) : Bool := entregoBoleto

def puedeLimitarPorElEquipaje (entregoGuia dioFormulario : Bool) : Bool :=
  entregoGuia && dioFormulario

/-- Art. 1042: el boleto nominativo no se cede "sin el consentimiento del transportador y, si no lo
es, tampoco podrá transferirse una vez iniciado el viaje." -/
def boletoTransferible (nominativo consiente viajeIniciado : Bool) : Bool :=
  if nominativo then consiente else !viajeIniciado

/-! ## La nave, el zarpe y el viaje (Arts. 1043 a 1048) -/

/-- Art. 1043: puede sustituir la nave "por otra de análogas condiciones, si con ello no se altera el
itinerario convenido y no se causa perjuicio al pasajero." -/
def puedeSustituirEnPasaje (analoga alteraItinerario perjudica : Bool) : Bool :=
  analoga && !alteraItinerario && !perjudica

/-- Art. 1044: la cancelación da "a la restitución de lo pagado e indemnización de perjuicios, a
menos que el transportador pruebe causa de fuerza mayor o caso fortuito." La prueba excusa la
indemnización, no la restitución (I-4409). -/
def porCancelacion (pagado perjuicios : Nat) (pruebaFuerzaMayor : Bool) : Nat :=
  pagado + if pruebaFuerzaMayor then 0 else perjuicios

/-- Art. 1045: en el atraso del zarpe puede pedir la resolución, el pasaje y daños, "a menos que el
transportador pruebe que no es responsable de dicha demora." La prueba excusa todo, a diferencia de
la cancelación (I-4600). -/
def porAtrasoDelZarpe (resuelve : Bool) (pasaje perjuicios : Nat) (pruebaNoSerResponsable : Bool) :
    Nat :=
  if resuelve && !pruebaNoSerResponsable then pasaje + perjuicios else 0

/-- Art. 1045: en la demora tiene "alojamiento y a alimentación si estuviere ésta incluida en el
precio convenido." -/
def prestacionesEnDemora (alimentacionIncluida : Bool) : Bool × Bool := (true, alimentacionIncluida)

/-- Art. 1046: si no llega, el capitán exige "el importe del pasaje, con la exclusión del valor de la
alimentación." -/
def pasajeDelAusente (pasaje alimentacion : Nat) : Nat := pasaje - alimentacion

/-- Art. 1047: quien desiste antes del zarpe "deberá pagar la mitad del importe del pasaje convenido,
salvo que se haya estipulado otra cosa." -/
def pagoPorDesistir (pasaje : Nat) (estipulado : Option Nat) : Nat := estipulado.getD (pasaje / 2)

example : pagoPorDesistir (usd 100) none = usd 50 ∧ pagoPorDesistir (usd 100) (some 0) = 0 := by
  decide

/-- Art. 1048: interrupción definitiva por fuerza mayor: "el pasaje deberá pagarse en proporción al
trayecto recorrido, sin lugar a indemnización." -/
def pasajeProporcional (pasaje recorrido total : Nat) : Nat := pasaje * recorrido / total

theorem proporcional_no_pasa_del_pasaje (p r t : Nat) (h : r ≤ t) :
    pasajeProporcional p r t ≤ p := by
  unfold pasajeProporcional
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_left p h)

/-! ## Responsabilidad (Arts. 1049 a 1053, 1055 y 1056) -/

inductive DanioDePasaje where
  | muerteOLesiones
  | equipajeDeCamarote
  | otroEquipaje
  deriving Repr, DecidableEq

/-- Art. 1050: se presume la culpa en muerte, lesiones y equipaje de camarote "si" el daño fue
"resultado directo de la deficiencia de la nave.", y en el otro equipaje, "independientemente de la
naturaleza del hecho". -/
def sePresumeCulpaEnPasaje (porDeficienciaDeLaNave : Bool) : DanioDePasaje → Bool
  | .otroEquipaje => true
  | _ => porDeficienciaDeLaNave

/-- Art. 1049: responde si el hecho ocurrió durante el transporte y le es imputable; "Incumbe a quien
los alega, probar los perjuicios y que el hecho que los ocasionó tuvo lugar durante la ejecución del
transporte." La culpa, fuera de las presunciones, se prueba. -/
def respondeEnPasaje (d : DanioDePasaje) (deficienciaDeLaNave pruebaPerjuicio pruebaDuranteTransporte
    pruebaCulpa pruebaContraria : Bool) : Bool :=
  pruebaPerjuicio && pruebaDuranteTransporte &&
    (pruebaCulpa || sePresumeCulpaEnPasaje deficienciaDeLaNave d) && !pruebaContraria

theorem otro_equipaje_no_pide_prueba_de_culpa :
    respondeEnPasaje .otroEquipaje false true true false false = true ∧
      respondeEnPasaje .muerteOLesiones false true true false false = false := by decide

/-- Art. 1051: el transportador "siempre será responsable", aunque haya confiado la ejecución a un
efectivo. Art. 1051: la responsabilidad "incluye expresamente la derivada de actos u omisiones del
transportador efectivo". Art. 1052: "En los casos en que el transportador y el transportador
efectivo sean responsables, lo serán solidariamente." -/
def demandables (hayEfectivo ejecutadoPorElEfectivo : Bool) : Bool × Bool :=
  (true, hayEfectivo && ejecutadoPorElEfectivo)

/-- Art. 1053: los acuerdos que agravan no se aplican al efectivo "a menos que éste haya manifestado
su consentimiento de modo expreso y ello conste por escrito." -/
def acuerdoDePasajeObligaAlEfectivo (consienteExpresamente consta : Bool) : Bool :=
  consienteExpresamente && consta

/-- Art. 1055: no responde por dinero, alhajas u objetos de gran valor "a menos que hayan sido
entregados al transportador en depósito". -/
def respondePorValores (entregadosEnDeposito : Bool) : Bool := entregadosEnDeposito

/-- Art. 1056: probada la culpa del pasajero, el juez "podrá eximir al transportador o atenuar su
responsabilidad". `rebaja` es la que fije el juez, en por ciento. -/
def trasCulpaDelPasajero (indemnizacion rebaja : Nat) (probada : Bool) : Nat :=
  if probada then indemnizacion - porcentaje (min rebaja 100) indemnizacion else indemnizacion

theorem sin_prueba_no_se_rebaja (i r : Nat) : trasCulpaDelPasajero i r false = i := rfl

/-! ## Tarifa y límites (Arts. 1057 a 1061) -/

/-- Art. 1057: en muerte o incapacidad total y permanente, "el transportista podrá indemnizar con el
valor de cien salarios básicos unificados". Las lesiones van según su gravedad, "sin que exceda el
máximo determinado anteriormente." El pago de la tarifa no cierra la acción por daños. -/
def tarifaDelArt1057 (sbu : Nat) (muerteOIncapacidadTotal : Bool) (segunGravedad : Nat) : Nat :=
  if muerteOIncapacidadTotal then 100 * sbu else min segunGravedad (100 * sbu)

theorem lesiones_no_pasan_de_cien_sbu (s g : Nat) : tarifaDelArt1057 s false g ≤ 100 * s := by
  simp only [tarifaDelArt1057, Bool.false_eq_true, ↓reduceIte]; omega

example : tarifaDelArt1057 (usd 482) true 0 = usd 48200 := by decide

/-- Art. 1058: el equipaje no pasa de los límites internacionales, salvo que "en forma expresa y por
escrito acuerden límites pecuniarios de responsabilidad superiores a los establecidos." -/
def limiteDelEquipaje (internacional : Nat) (acordadoPorEscrito : Option Nat) : Nat :=
  max internacional (acordadoPorEscrito.getD 0)

theorem el_acuerdo_no_baja_el_limite (i : Nat) (a : Option Nat) : i ≤ limiteDelEquipaje i a :=
  Nat.le_max_left _ _

/-- Art. 1059: el dependiente tiene los mismos derechos "siempre que prueben que actuaron en el
ejercicio de sus funciones." -/
def dependienteDePasajeInvoca (pruebaFunciones : Bool) : Bool := pruebaFunciones

/-- Art. 1060: los límites rigen "para el total de las sumas exigibles respecto de todas las
reclamaciones" de un mismo pasajero en un mismo evento; con varios pasajeros se aplica a cada uno.
Art. 1061: no hay límite con intención o conocimiento probable
del daño. Art. 1061: no podrá acogerse al límite "si se probare que la muerte, pérdidas o daños fueron
consecuencia de un acto u omisión suyo, ejecutado con intención de causar tales daños". -/
def totalDelEvento (reclamosDeUnPasajero : List Nat) (limite : Nat) (intencion : Bool) : Nat :=
  if intencion then reclamosDeUnPasajero.sum else min reclamosDeUnPasajero.sum limite

example : totalDelEvento [usd 60, usd 70] (usd 100) false = usd 100 ∧
    totalDelEvento [usd 60, usd 70] (usd 100) true = usd 130 := by decide

/-! ## Devolución del equipaje (Arts. 1062 y 1063) -/

/-- Art. 1062: se presume devuelto íntegro salvo reclamo escrito "al tiempo de la entrega, o en los
tres días siguientes a la fecha del desembarco o devolución"; si no se dio el formulario, pierde "la
presunción establecida en el inciso primero y del derecho a limitar responsabilidad." Art. 1063:
tampoco hay presunción si reclama en la revisión conjunta. Art. 1063: cuando el equipaje "es
examinado conjuntamente por el transportador o sus dependientes y por el pasajero". -/
def sePresumeDevueltoIntegro (dioFormulario : Bool) (reclamoEnDia : Option Nat)
    (reclamoEnRevisionConjunta : Bool) : Bool :=
  dioFormulario && !reclamoEnRevisionConjunta && reclamoEnDia.all (fun d => decide (3 < d))

example : sePresumeDevueltoIntegro true none false = true ∧
    sePresumeDevueltoIntegro true (some 3) false = false ∧
    sePresumeDevueltoIntegro false none false = false := by decide

/-! ## Irrenunciabilidad y jueces (Arts. 1065 y 1066) -/

/-- Art. 1065: "Sólo serán válidas las cláusulas insertas en los boletos, que aumenten los derechos
en favor del pasajero." `ley` y `pactado` miden un derecho del pasajero. -/
def derechoDelPasajero (ley pactado : Nat) : Nat := max ley pactado

theorem el_boleto_no_resta (l p : Nat) : l ≤ derechoDelPasajero l p := Nat.le_max_left _ _

/-- Art. 1065: en el transporte gratuito rigen las normas de responsabilidad "siempre que el pasajero
pruebe la culpa o negligencia del transportador." -/
def respondeEnGratuito (pruebaCulpa : Bool) : Bool := pruebaCulpa

/-- Art. 1066: a elección del demandante, el juez del domicilio o sede del demandado, o el "del lugar
de iniciación o término del viaje". -/
def competenteEnPasaje (domicilioOSede inicioOTermino : Bool) : Bool :=
  domicilioOSede || inicioOTermino

end LeyesEcuador.CodigoComercio.Operaciones
