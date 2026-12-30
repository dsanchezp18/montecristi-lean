import LeyesEcuador.Basico

/-!
# Remolque y averías (Código de Comercio, Arts. 1069, 1071 a 1075, 1077, 1078, 1083 a 1085, 1087, 1089 a 1093, 1095 a 1100)

Autor: Daniel Sánchez

Los montos están en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Remolque (Arts. 1069, 1071 a 1075) -/

inductive NaveDelRemolque where
  | remolcadora
  | remolcada
  deriving Repr, DecidableEq

/-- Art. 1069: en el remolque-maniobra "La nave remolcadora conservará la dirección de la maniobra,
salvo acuerdo expreso en contrario de las partes". -/
def dirigeLaManiobra (acuerdoExpresoEnContrario : Bool) : NaveDelRemolque :=
  if acuerdoExpresoEnContrario then .remolcada else .remolcadora

/-- Art. 1071: la remolcadora debe estar "en buenas condiciones de navegabilidad, equipada y
tripulada según indique el certificado de dotación mínima" y ser apta para el contrato. -/
def remolcadoraOperativa (navegable equipada dotacionMinima apta : Bool) : Bool :=
  navegable && equipada && dotacionMinima && apta

/-- Art. 1072: cada propietario responde de su culpa, pero en el abordaje con una tercera, si dirigía
la remolcadora, "el convoy será considerado como una sola unidad de transporte" y el propietario de
la remolcada puede repetir. Da si cada uno (remolcadora, remolcada) responde frente al tercero. -/
def respondenFrenteATercero (abordajeConTercera dirigeRemolcadora culpaRemolcadora
    culpaRemolcada : Bool) : Bool × Bool :=
  if abordajeConTercera && dirigeRemolcadora then
    (culpaRemolcadora || culpaRemolcada, culpaRemolcadora || culpaRemolcada)
  else (culpaRemolcadora, culpaRemolcada)

example : respondenFrenteATercero true true true false = (true, true) ∧
    respondenFrenteATercero false true true false = (true, false) := by decide

/-- Art. 1073: "Serán nulas las cláusulas de exoneración de responsabilidad por daños que resulten de
la inobservancia de esta disposición". -/
def clausulaDeExoneracionValida (danioPorFaltaDePrecaucion : Bool) : Bool :=
  !danioPorFaltaDePrecaucion

/-- Art. 1074: el remolque-maniobra se presume iniciado con las operaciones preparatorias y termina
"cuando quien dirige la maniobra dispone su término o el retiro del remolcador." -/
def dentroDeLaManiobra (preparativos instante : Nat) (termino : Option Nat) : Bool :=
  decide (preparativos ≤ instante) && termino.all (fun t => decide (instante ≤ t))

/-- Art. 1075: hay remuneración de salvamento si en el remolque sobreviene peligro que dé lugar a
servicios especiales, "o cuando éstos no puedan considerarse comprendidos en las obligaciones
normales". -/
def remuneraComoSalvamento (peligroConServiciosEspeciales fueraDeLasObligaciones : Bool) : Bool :=
  peligroConServiciosEspeciales || fueraDeLasObligaciones

/-! ## Qué es avería y quién la soporta (Arts. 1077, 1078, 1083 a 1085, 1087) -/

inductive Calificacion where
  | gastoOrdinario
  | gruesa
  | particular
  deriving Repr, DecidableEq

structure Hecho where
  /-- Pilotaje, remolque, derechos portuarios, carga, descarga u otro gasto ordinario. -/
  ordinario : Bool := false
  deliberado : Bool := false
  paraSalvar : Bool := false
  riesgoConocidoYEfectivo : Bool := false
  culpaDeUnaParte : Bool := false
  /-- Es uno de los casos de las letras a) a k) del Art. 1087. -/
  enumeradoEnElArt1087 : Bool := false

/-- Art. 1077: "no son averías los gastos ordinarios". Art. 1087: son gruesas los daños y gastos
"que se causen deliberadamente para salvar la nave, su cargamento o ambas cosas a la vez, de un
riesgo conocido y efectivo", y las letras a) a k), como "Los gastos de la liquidación de la avería."
Art. 1083: particulares los daños y gastos "que no
merezcan la calificación de avería gruesa o común." Art. 1096: "Habrá lugar a la
liquidación de la avería gruesa o común, aunque el suceso que hubiere originado el daño o gasto, se
haya debido a culpa de una de las partes". -/
def calificar (h : Hecho) : Calificacion :=
  if h.ordinario then .gastoOrdinario
  else if h.enumeradoEnElArt1087 ||
      (h.deliberado && h.paraSalvar && h.riesgoConocidoYEfectivo) then .gruesa
  else .particular

theorem la_culpa_no_cambia_la_calificacion (o d s r a b e : Bool) :
    calificar ⟨o, d, s, r, a, e⟩ = calificar ⟨o, d, s, r, b, e⟩ := rfl

/-- Art. 1078: los gastos ordinarios son "de cuenta y de cargo del transportador o fletante, a menos
que otras reglas de este libro o el acuerdo de las partes establezcan otra cosa." -/
def gastoOrdinarioDelTransportador (otraReglaOAcuerdo : Bool) : Bool := !otraReglaOAcuerdo

/-- Art. 1084: "El propietario de la cosa que hubiese sufrido el daño o causado el gasto, soportará
la avería simple o particular, sin perjuicio de su derecho para perseguir las responsabilidades que
correspondan." Art. 1085: las asume "El dueño de la cosa que dio lugar al gasto o causó el daño". Se
lee que el primero la soporta y repite contra el segundo (I-4410). Devuelve lo que carga al final el
que sufrió y el que causó. -/
def averiaParticular (danio : Nat) (hayCosaCausanteAjena : Bool) : Nat × Nat :=
  if hayCosaCausanteAjena then (0, danio) else (danio, 0)

theorem averia_particular_se_cubre (d : Nat) (h : Bool) :
    (averiaParticular d h).1 + (averiaParticular d h).2 = d := by
  cases h <;> simp [averiaParticular]

/-! ## La avería gruesa (Arts. 1089 a 1093) -/

/-- Art. 1089: la decisión "corresponderá exclusivamente al capitán de la nave o a quien haga sus
veces". -/
def puedeDecidirAveriaGruesa (esCapitanOQuienHagaSusVeces : Bool) : Bool :=
  esCapitanOQuienHagaSusVeces

/-- Art. 1090: el capitán deja constancia en la bitácora con "la fecha, hora y lugar del
acontecimiento, las medidas ordenadas por el capitán y sus fundamentos." -/
def constanciaCompleta (fecha hora lugar medidas fundamentos : Bool) : Bool :=
  fecha && hora && lugar && medidas && fundamentos

inductive Fedatario where
  | notario
  | consul
  | tribunalLocal
  deriving Repr, DecidableEq

/-- Art. 1091: la ratificación va ante notario; en el extranjero con efectos en el Ecuador, "ante el
cónsul ecuatoriano, y en su defecto, ante un notario o ante el tribunal local competente." -/
def ratificacionValida (enElExtranjeroConEfectos hayConsul : Bool) (ante : Fedatario) : Bool :=
  if enElExtranjeroConEfectos then
    (if hayConsul then ante == .consul else ante != .consul)
  else ante == .notario

inductive Partida where
  | consecuenciaDelActo
  | liquidacionEIntereses
  | demora
  | perdidaIndirecta
  deriving Repr, DecidableEq

/-- Art. 1092: se admiten las consecuencias del acto, la liquidación y los intereses; la demora y las
pérdidas indirectas "no serán admitidos en avería gruesa o común." -/
def admisible : Partida → Bool
  | .consecuenciaDelActo | .liquidacionEIntereses => true
  | _ => false

/-- Art. 1093: el gasto para evitar una pérdida abonable se admite "solamente hasta el límite del
valor del daño o pérdida evitada o del gasto economizado." -/
def gastoSustitutoAdmitido (gasto evitado : Nat) : Nat := min gasto evitado

/-! ## Contribución y liquidación (Arts. 1095 a 1100) -/

/-- Art. 1095: la gruesa es de cargo "de la nave, del flete y de las mercancías que existan en ella
al tiempo de producirse aquellas." y se paga "por contribución proporcional al valor de los bienes
mencionados." Art. 1099: las mercaderías "que no
estén aún embarcadas en la nave, no contribuyen". -/
def contribuciones (averia valorNave valorFlete : Nat) (mercanciasABordo : List Nat) : List Nat :=
  repartir averia (valorNave :: valorFlete :: mercanciasABordo)

theorem no_se_cobra_mas_que_la_averia (a n f : Nat) (m : List Nat) :
    (contribuciones a n f m).sum ≤ a := repartir_sum_le _ _

example : contribuciones (usd 100) (usd 600) (usd 100) [usd 300] = [usd 60, usd 10, usd 30] := by
  decide

/-- Art. 1097: se liquida por los valores "en la fecha y en el lugar donde termina la expedición
marítima, a menos que exista acuerdo entre las partes." -/
def valorParaLiquidar (alTerminar : Nat) (acordado : Option Nat) : Nat := acordado.getD alTerminar

inductive Designa where
  | convenidoDeAntemano
  | acuerdo
  | juezDelPuertoDeDescarga
  deriving Repr, DecidableEq

/-- Art. 1098: sin liquidador convenido ni acuerdo, "cualquiera de los interesados podrá solicitar el
nombramiento al juez competente del puerto donde termina la descarga." -/
def quienDesignaLiquidador (convenido hayAcuerdo : Bool) : Designa :=
  if convenido then .convenidoDeAntemano
  else if hayAcuerdo then .acuerdo else .juezDelPuertoDeDescarga

/-- Art. 1100: perdida después la nave, contribuyen a la primera avería los efectos salvados "según
el valor que tengan atendiendo su estado, y con la deducción de los gastos hechos para salvarlos." -/
def valorContribuyenteTrasSegundoAccidente (valorEnSuEstado gastosDeSalvamento : Nat) : Nat :=
  valorEnSuEstado - gastosDeSalvamento

/-- Art. 1100: "Los efectos arrojados no contribuyen al pago de los daños acaecidos después de su
echazón, a las mercaderías salvadas." -/
def contribuyeElArrojado (danioPosteriorALaEchazon : Bool) : Bool := !danioPosteriorALaEchazon

end LeyesEcuador.CodigoComercio.Operaciones
