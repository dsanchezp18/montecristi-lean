import LeyesEcuador.Basico

/-!
# La asistencia y el salvamento (Código de Comercio, Arts. 1142 a 1167)

Autor: Daniel Sánchez

Los montos están en centavos. Lean prueba que la compensación especial nunca pasa del doble de
los gastos (Art. 1153) y que la recompensa no pasa del valor de lo asistido (Art. 1151).
-/

namespace LeyesEcuador.CodigoComercio.Salvamento

/-! ## Arts. 1142 a 1148: contrato, ámbito y obligaciones -/

/-- Art. 1142: hay que dar fianza "A petición del rescatador; toda persona responsable de un pago
en virtud del presente capítulo, habrá de constituir fianza suficiente, respecto de la
reclamación del salvador, incluidos intereses y costas". Art. 1163: "toda persona responsable de
un pago en virtud de la presente sección habrá de constituir fianza suficiente". -/
def debeDarFianza (responsableDePago loPideElRescatador : Bool) : Bool :=
  responsableDePago && loPideElRescatador

/-- Art. 1142 y Art. 1164: "Sin el consentimiento del rescatador la nave y otros bienes salvados no
podrán ser retirados del primer puerto o lugar al que hayan llegado" hasta que haya fianza
suficiente. -/
def puedenRetirarse (consientElRescatador fianzaConstituida : Bool) : Bool :=
  consientElRescatador || fianzaConstituida

/-- Art. 1143: las reglas se aplican salvo que el contrato disponga lo contrario; "No serán
aplicables a" auxilios a naves de guerra o públicas en servicio oficial ni a "la remoción de
restos náufragos". "También se aplicarán si la nave asistida y la asistente pertenecen a un mismo
dueño", por eso el dueño no es un dato. -/
def seAplicanLasReglas (contratoLoExcluye navePublicaEnServicioOficial remocionDeRestos : Bool) :
    Bool :=
  !contratoLoExcluye && !navePublicaEnServicioOficial && !remocionDeRestos

/-- Art. 1144: el contrato se deja sin efecto o se modifica si "se ha firmado bajo presión o engaño
de peligro y, además, sus términos no sean equitativos", o si el pago es "excesivamente elevado o
demasiado bajo". -/
def puedeRevisarseElContrato (presionOEngano terminosInequitativos pagoDesproporcionado : Bool) :
    Bool :=
  (presionOEngano && terminosInequitativos) || pagoDesproporcionado

/-- La sola presión, con términos equitativos y pago proporcionado, no basta. -/
example : puedeRevisarseElContrato true false false = false := by decide

/-! ## Arts. 1148 a 1151: la recompensa -/

/-- Art. 1148: hay remuneración "Cuando se auxilie una nave u otros bienes en peligro" o cuando los
servicios "tengan por objeto prevenir, evitar o atenuar daños al medio ambiente". Art. 1149: "es
necesario que las operaciones de asistencia hayan tenido un resultado útil, a menos que
expresamente se haya convenido otra cosa". -/
def hayRecompensa (auxilioABienes protegeElAmbiente resultadoUtil pactoSinResultado : Bool) :
    Bool :=
  (auxilioABienes || protegeElAmbiente) && (resultadoUtil || pactoSinResultado)

/-- Art. 1150: "La remuneración debe fijarse con la intención de alentar las operaciones de
asistencia". Art. 1151: "no puede exceder al valor de los bienes asistidos en el momento del
término de la operación de asistencia". La cifra que fije el tribunal con los criterios del Art.
1150 se recorta a ese valor. -/
def recompensa (fijada valorAsistido : Centavos) : Centavos := min fijada valorAsistido

theorem recompensa_hasta_el_valor (f v : Centavos) : recompensa f v ≤ v := Nat.min_le_right _ _

/-! ## Arts. 1152 a 1155: la compensación especial -/

/-- Art. 1154: son gastos "los gastos personales que razonablemente haya tenido el rescatador en la
operación de rescate, y una cantidad equitativa correspondiente al equipo y al personal". -/
def gastosDelRescatador (personales equipoYPersonal : Centavos) : Centavos :=
  personales + equipoYPersonal

/-- Art. 1153: el incremento es "hasta un máximo del treinta por ciento de los gastos", y el
tribunal puede subirlo "sin que en ningún caso el aumento total sea superior al ciento por ciento
de los gastos efectuados por el salvador". -/
def topeDeIncremento (loFijaElTribunalPorEquidad : Bool) : Nat :=
  if loFijaElTribunalPorEquidad then 100 else 30

/-- Art. 1152: hay compensación especial si la nave o su carga amenazaban el ambiente y la
recompensa no llegó a ella, "una compensación especial que sea equivalente a sus gastos". Art.
1153: el incremento procede si el rescatador evitó o redujo el daño. -/
def compensacionEspecial (amenazaAmbiental evitoOReducjoDano tribunal : Bool)
    (incrementoPedido : Nat) (gastos : Centavos) : Centavos :=
  if !amenazaAmbiental then 0
  else if evitoOReducjoDano then
    gastos + porcentaje (min incrementoPedido (topeDeIncremento tribunal)) gastos
  else gastos

theorem compensacion_hasta_el_doble (a e t : Bool) (i g : Nat) :
    compensacionEspecial a e t i g ≤ (2 * g : Nat) := by
  have h : min i (topeDeIncremento t) ≤ 100 :=
    Nat.le_trans (Nat.min_le_right _ _) (by cases t <;> decide)
  have hp : porcentaje (min i (topeDeIncremento t)) g ≤ (g : Nat) := by
    unfold porcentaje
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100 g]; exact Nat.mul_le_mul_left g h)
  have h2 : g ≤ 2 * g := Nat.le_mul_of_pos_left g (by decide)
  unfold compensacionEspecial
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_trans (Nat.add_le_add_left hp g) (Nat.le_of_eq (Nat.two_mul g).symm)
    · exact h2

/-- Art. 1152: el derecho nace si la recompensa no es "al menos equivalente a la compensación
especial calculable". Se paga la compensación menos la recompensa ya obtenida (I-4504). La
compensación que abre el derecho es la de este artículo, igual a los gastos y sin el incremento del
Art. 1153 (I-4624). -/
def complementoPorEncimaDeLaRecompensa (gastos especial recompensaObtenida : Centavos) : Centavos :=
  if gastos ≤ recompensaObtenida then 0 else especial - recompensaObtenida

/-- Gastos de US$ 10.000, con éxito ambiental y el máximo ordinario del 30 %, y una recompensa de
US$ 4.000: el propietario paga US$ 9.000 más. -/
example : complementoPorEncimaDeLaRecompensa (usd 10000)
    (compensacionEspecial true true false 50 (usd 10000)) (usd 4000) = usd 9000 := by decide

/-- Art. 1155: por negligencia "se le podrá privar total o parcialmente de cualquier compensación
especial". Art. 1160: el rescatador puede ser privado "total o parcialmente del pago" si la
necesidad o dificultad vino de su culpa, o por fraude. La rebaja la fija el juez. -/
def pagoTrasPrivacion (debido : Centavos) (culpaOFraude : Bool) (porcentajePrivado : Nat) :
    Centavos :=
  if culpaOFraude then debido - porcentaje (min porcentajePrivado 100) debido else debido

theorem privacion_no_aumenta (d : Centavos) (c : Bool) (p : Nat) :
    pagoTrasPrivacion d c p ≤ d := by
  unfold pagoTrasPrivacion
  split
  · exact Nat.sub_le _ _
  · exact Nat.le_refl d

/-! ## Arts. 1156 a 1167: reparto, exclusiones, retención y competencia -/

/-- Art. 1157: el reparto dentro de cada nave rescatadora "se regulará por la ley del país cuyo
pabellón enarbole la respectiva nave rescatadora"; si no se rescató desde una nave, "por la ley
que rija el contrato celebrado entre el rescatador y sus dependientes". -/
inductive LeyDelReparto where
  | pabellon
  | delContratoLaboral
  deriving Repr, DecidableEq

def leyDelReparto (desdeUnaNave : Bool) : LeyDelReparto :=
  if desdeUnaNave then .pabellon else .delContratoLaboral

/-- Art. 1158: "Las personas cuyas vidas han sido rescatadas no deben remuneración alguna", pero el
salvador de vidas "tiene derecho a una parte equitativa de la remuneración" del
rescatador de la nave o bienes, si intervino en un accidente que da lugar a asistencia. -/
def participaElSalvadorDeVidas (accidenteConAsistencia salvoVidas : Bool) : Bool :=
  accidenteConAsistencia && salvoVidas

/-- Art. 1159: con contrato previo no hay pago "a menos que los servicios prestados, excedan
razonablemente a lo estipulado". Art. 1161: los servicios contra "la prohibición expresa y
razonable del propietario o del capitán de la nave" no dan lugar a pagos. -/
def hayPagoPorLaSeccion (contratoPrevio excedeLoPactado contraProhibicionRazonable : Bool) : Bool :=
  (!contratoPrevio || excedeLoPactado) && !contraProhibicionRazonable

/-- Art. 1145, letra b): los servicios prestados por orden de autoridad o espontáneamente "no se
verán afectos a la prohibición expresa y razonable del capitán" cuando la nave amenaza la
navegación o el ambiente. -/
def laProhibicionPriva (prohibido poneEnPeligroNavegacionOAmbiente : Bool) : Bool :=
  prohibido && !poneEnPeligroNavegacionOAmbiente

/-- Art. 1147, letra b): si el dueño o capitán pidió otros asistentes, la remuneración "no
resultará afectado, si se demuestra que esa intervención no era necesaria". -/
def afectaLaRemuneracion (intervinoOtroPedidoPorElDueno eraInnecesaria : Bool) : Bool :=
  intervinoOtroPedidoPorElDueno && !eraInnecesaria

/-- Art. 1162: "El salvador no podrá hacer valer su derecho de retención si, en debida forma, se la
ha ofrecido o ha sido constituida en su favor fianza suficiente". -/
def puedeRetener (fianzaOfrecida fianzaConstituida : Bool) : Bool :=
  !fianzaOfrecida && !fianzaConstituida

/-- Art. 1165: cuando hay un pago provisional "se reducirá proporcionalmente la fianza". Se lee
como restar lo pagado (I-4505). -/
def fianzaTrasPagoProvisional (fianza pago : Centavos) : Centavos := fianza - pago

theorem el_pago_provisional_no_sube_la_fianza (f p : Centavos) :
    fianzaTrasPagoProvisional f p ≤ f := Nat.sub_le _ _

/-- Art. 1166: sin tribunal precisado, es competente "a opción del demandante" el de:
Art. 1166: "Cuando por voluntad de las partes deba un tribunal ordinario conocer". -/
inductive Foro where
  | domicilioDelDemandado
  | puertoDeLlegadaDeLosBienes
  | lugarDeLaGarantia
  | lugarDeRetencion
  | lugarDelServicio
  deriving Repr, DecidableEq

/-- Art. 1166: el actor escoge cualquiera de los cinco. Art. 1167: con arbitraje, designa el
árbitro "cualquiera de los tribunales señalados en el artículo precedente, a elección del
demandante". -/
def foroCompetente (tribunalPrecisado : Option Foro) (eleccionDelActor : Foro) : Foro :=
  tribunalPrecisado.getD eleccionDelActor

theorem sin_pacto_escoge_el_actor (f : Foro) : foroCompetente none f = f := rfl

end LeyesEcuador.CodigoComercio.Salvamento
