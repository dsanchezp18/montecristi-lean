import LeyesEcuador.Basico

/-!
# Arribada forzosa, abordaje y naufragio (Código de Comercio, Arts. 1103 a 1105, 1107 a 1112, 1114 a 1119)

Autor: Daniel Sánchez

Los montos están en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Arribada forzosa (Arts. 1103 y 1104) -/

/-- Art. 1103: es legítima la de caso fortuito o fuerza mayor, "e ilegítima la que procede del dolo,
negligencia o impericia del capitán." -/
def arribadaLegitima (casoFortuito doloNegligenciaOImpericia : Bool) : Bool :=
  casoFortuito && !doloNegligenciaOImpericia

/-- Art. 1104: los gastos "podrán constituirse en avería gruesa si ella se ha efectuado en interés
común de la nave, la carga y el flete; en los demás casos, serán de cargo del interesado". -/
def gastosPuedenSerAveriaGruesa (interesNave interesCarga interesFlete : Bool) : Bool :=
  interesNave && interesCarga && interesFlete

/-! ## Abordaje (Arts. 1105, 1107 a 1112 y 1114) -/

/-- Art. 1105: se aplica a la colisión y al daño por desplazamiento de una nave "aunque no llegue a
producirse una colisión." -/
def esAbordaje (colision danioPorDesplazamiento : Bool) : Bool := colision || danioPorDesplazamiento

inductive Ley where
  | delEstadoDeLasAguas
  | delTribunalDeLaDemanda
  deriving Repr, DecidableEq

/-- Art. 1107: rige la ley del Estado de las aguas; en aguas sin soberanía, "la ley del país ante
cuyos tribunales se interponga la demanda." -/
def leyDelAbordaje (aguasDeUnEstado : Bool) : Ley :=
  if aguasDeUnEstado then .delEstadoDeLasAguas else .delTribunalDeLaDemanda

/-- Art. 1108: a elección del reclamante, el tribunal del domicilio del demandado o el del puerto
donde la nave responsable se refugió, fue retenida, embargada o secuestrada. Art. 1108: "el
reclamante podrá acudir, a su elección". -/
def competenteEnAbordaje (domicilioDelDemandado puertoDeLaNave : Bool) : Bool :=
  domicilioDelDemandado || puertoDeLaNave

/-- Art. 1109: con fuerza mayor, caso fortuito o duda, "los daños serán soportados individualmente
por quienes los hubieren sufrido." Art. 1110: con culpa de una nave, "los daños serán de
responsabilidad de su armador." Art. 1111: con culpa de varias, cada armador en la proporción de su
culpa: "el total de los perjuicios será soportado
por el armador de cada una de ellas". `culpas` es el grado de cada nave; todos en cero es el caso fortuito o dudoso. -/
def reparteElDanio (danio : Nat) (culpas : List Nat) : List Nat := repartir danio culpas

example : reparteElDanio 100 [1, 0] = [100, 0] ∧ reparteElDanio 100 [3, 1] = [75, 25] ∧
    reparteElDanio 100 [0, 0] = [0, 0] := by decide

theorem no_se_reparte_mas_que_el_danio (d : Nat) (c : List Nat) : (reparteElDanio d c).sum ≤ d :=
  repartir_sum_le _ _

inductive Danio where
  | muerteOLesiones
  | cargamento
  deriving Repr, DecidableEq

/-- Art. 1112: por muerte o lesiones los culpables son "solidariamente obligados"; "Respecto de los
daños en los cargamentos, no habrá solidaridad entre las naves culpables". -/
def haySolidaridad : Danio → Bool
  | .muerteOLesiones => true
  | .cargamento => false

/-- Art. 1112: quien pagó más que su porcentaje de culpa "podrá repetir contra el armador de la otra
u otras naves por el exceso que hubiere pagado." -/
def repeticion (pagado totalDelDanio porcentajeDeCulpa : Nat) : Nat :=
  pagado - porcentaje porcentajeDeCulpa totalDelDanio

example : repeticion (usd 100) (usd 100) 40 = usd 60 ∧ repeticion (usd 30) (usd 100) 40 = 0 := by
  decide

/-- Art. 1114: si la nave abordada naufraga camino al puerto, la pérdida "será considerada como
consecuencia del abordaje, salvo prueba en contrario." -/
def perdidaImputadaAlAbordaje (abordada naufragoEnLaRuta pruebaContraria : Bool) : Bool :=
  abordada && naufragoEnLaRuta && !pruebaContraria

/-! ## Naufragio (Arts. 1115 a 1119) -/

/-- Art. 1115: las pérdidas son de cuenta de cada dueño, "perteneciéndoles en la misma proporción los
restos que se salven." La proporción es la del valor que cada uno tenía embarcado (I-4411). -/
def repartirRestos (valorDeLosRestos : Nat) (interesDeCadaDueno : List Nat) : List Nat :=
  repartir valorDeLosRestos interesDeCadaDueno

/-- Art. 1116: los gastos del salvamento se satisfacen "antes de entregárselos, y con preferencia a
cualquier otra obligación, si las mercaderías se vendiesen." Devuelve salvamento pagado y remanente
para lo demás. -/
def ventaDeSalvados (precio gastosDeSalvamento : Nat) : Nat × Nat :=
  (min precio gastosDeSalvamento, precio - gastosDeSalvamento)

def puedeEntregarse (pagadoElSalvamento : Bool) : Bool := pagadoElSalvamento

/-- Art. 1117: naufragada una nave del convoy, la carga salvada se reparte "en proporción a lo que
cada uno pueda recibir para transportar en forma segura." Lo que no cabe en ninguna queda fuera del
reparto: "se salvará con preferencia los objetos de más valor y menos volumen". -/
def repartirCargaSalvada (carga : Nat) (capacidadesSeguras : List Nat) : List Nat :=
  repartir (min carga capacidadesSeguras.sum) capacidadesSeguras

example : repartirCargaSalvada 100 [10, 10] = [10, 10] ∧
    repartirCargaSalvada 8 [10, 30] = [2, 6] := by decide

/-- Art. 1117: el capitán náufrago ratifica la protesta "dentro de las veinticuatro horas de la
llegada al primer puerto." -/
def ratificacionDeProtestaOportuna (horasDesdeLaLlegada : Nat) : Bool :=
  decide (horasDesdeLaLlegada ≤ 24)

/-- Art. 1118: puede arribar al puerto de consignación con consentimiento de cargadores, oficiales y
pasajeros, "pero no lo podrá verificar, aun con este consentimiento, en tiempo de guerra o cuando el
puerto sea de acceso difícil y peligroso." -/
def puedeArribarAlPuertoDeConsignacion (consienten guerra accesoPeligroso : Bool) : Bool :=
  consienten && !guerra && !accesoPeligroso

/-- Art. 1119: la autoridad puede vender lo necesario si no hay quien pague, "cuando fuese peligrosa
la conservación de la carga, o cuando en el término de un año no se hubiese podido averiguar quienes
fueron sus legítimos dueños." -/
def puedeVenderseLaCarga (hayInteresadoQuePague peligrosaDeConservar duenosConocidos : Bool)
    (aniosBuscando : Nat) : Bool :=
  !hayInteresadoQuePague || peligrosaDeConservar || (!duenosConocidos && decide (1 ≤ aniosBuscando))

end LeyesEcuador.CodigoComercio.Operaciones
