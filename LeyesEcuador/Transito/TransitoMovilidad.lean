import LeyesEcuador.COIP.COIPContravenciones
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Transito.TransitoPuntos

/-!
# Velocidad, motocicletas, playas y vehículos eléctricos (LOTTTSV, Arts. 64D, 64I, 181, 181.1, 196C, 204C, 209, 214C a 214E y 214S)

Autor: Daniel Sánchez

Reglas de circulación de la ley de tránsito y la contravención del COIP que les corresponde. Los Arts.
64D, 64I, 181, 181.1 y 196C son del R.O.-7S. 380, 30-IX-2026.
-/

namespace LeyesEcuador.Transito

open Constitucion (alMenos)
open COIP (SancionTransito primeraClase multaPorClase)

/-! ## Art. 214S: velocidad en zonas protegidas -/

inductive Zona where
  | pacificada
  | escolar
  deriving DecidableEq, Repr

/-- Art. 214S: en las zonas pacificadas la velocidad permitida "no excederá de 30 km/h". "La velocidad
máxima en zonas escolares será de 20km/h; en dichas zonas no existirá un rango moderado." -/
def velocidadMaxima : Zona → Nat
  | .pacificada => 30
  | .escolar => 20

/-- Multa y puntos por exceder el límite. El COIP distingue el exceso dentro del rango moderado (Art. 389,
cuarta clase, sin puntos) del que lo pasa (Art. 386, primera clase). `topeModerado` es la velocidad más
alta del rango moderado; la fija el reglamento y no cuenta en la zona escolar. -/
def sancionPorVelocidad (z : Zona) (velocidad topeModerado : Nat) : Option SancionTransito :=
  if velocidad ≤ velocidadMaxima z then none
  else match z with
    | .escolar => some (primeraClase .excesoVelocidad)
    | .pacificada =>
      if velocidad ≤ topeModerado then (multaPorClase 4).map (⟨⟨0, 0⟩, ·, 0⟩)
      else some (primeraClase .excesoVelocidad)

/-- En una zona escolar, un kilómetro por hora de más cuesta un salario básico y diez puntos. -/
theorem un_kilometro_en_zona_escolar (tope : Nat) :
    sancionPorVelocidad .escolar 21 tope = some ⟨⟨0, 0⟩, 100, 10⟩ := rfl

/-- El mismo kilómetro de más en una zona pacificada, dentro del rango moderado, cuesta el treinta por
ciento y ningún punto. -/
example : sancionPorVelocidad .pacificada 31 40 = some ⟨⟨0, 0⟩, 30, 0⟩ := by decide

/-- Tres excesos en zona escolar dejan la licencia en cero. -/
theorem tres_excesos_escolares_agotan_la_licencia :
    let s := primeraClase .excesoVelocidad
    trasSancion (trasSancion (trasSancion puntosIniciales s) s) s = 0 := by decide

/-! ## Arts. 64D, 181 y 204C: motocicletas -/

/-- Quien reparte a domicilio en motocicleta. -/
structure Repartidor where
  licenciaDeMotocicleta : Bool
  cascoConPlaca : Bool
  chalecoConPlaca : Bool
  mochilaConPlacaSinObstruir : Bool
  inscritoEnElRegistro : Bool
  llevaPasajero : Bool
  deriving DecidableEq, Repr

/-- Art. 64D: hace falta "la licencia de conducir correspondiente para motocicletas", casco y "chaleco
reflectivo, que contenga de forma visible, legible y permanente el número de placa de la motocicleta". La
mochila tampoco puede obstruir la visibilidad.

Art. 64D: además hay que "inscribirse de manera obligatoria en el Registro Nacional de Conductores y
Vehículos", y "queda expresamente prohibido transportar acompañantes o pasajeros." -/
def repartidorEnRegla (r : Repartidor) : Bool :=
  r.licenciaDeMotocicleta && r.cascoConPlaca && r.chalecoConPlaca && r.mochilaConPlacaSinObstruir &&
    r.inscritoEnElRegistro && !r.llevaPasajero

/-- El COIP (Art. 389, numerales 13 a 15) castiga como cuarta clase no exhibir la placa, usar una mochila
que obstruya o no estar inscrito. El numeral 13 se conforma con la placa en el casco, el chaleco o la
mochila; la ley de tránsito la pide en los tres (I-2226). `mochilaObstruye` va aparte. -/
def contravencionDelRepartidor (placaEnCasco placaEnChaleco placaEnMochila mochilaObstruye inscrito : Bool) :
    Option Nat :=
  if !(placaEnCasco || placaEnChaleco || placaEnMochila) || mochilaObstruye || !inscrito then
    multaPorClase 4
  else none

/-- Llevar la placa solo en el casco incumple la ley de tránsito y no es la contravención del COIP. -/
theorem placa_solo_en_el_casco :
    repartidorEnRegla ⟨true, true, false, false, true, false⟩ = false ∧
      contravencionDelRepartidor true false false false true = none := by decide

/-- Art. 181: los conductores de motocicletas "deberán portar obligatoriamente un casco de seguridad
homologado, así como una prenda reflectiva." No distingue la hora.

Art. 204C: conductores y pasajeros visten chalecos retrorreflectivos "cuando se conduzca entre las 18:00 y
las 6:00 horas". Hora en minutos desde la medianoche. -/
def prendaReflectivaObligatoria (esConductor : Bool) (minuto : Nat) : Bool :=
  esConductor || decide (18 * 60 ≤ minuto) || decide (minuto ≤ 6 * 60)

/-- Al mediodía el conductor la necesita y el acompañante no. -/
example : prendaReflectivaObligatoria true 720 = true ∧ prendaReflectivaObligatoria false 720 = false ∧
    prendaReflectivaObligatoria false 1080 = true := by decide

/-- Art. 204C: se transita por la derecha "a distancia no mayor de un (1) metro de la acera u orilla".
Centímetros. -/
def distanciaALaOrillaValida (centimetros : Nat) : Bool := decide (centimetros ≤ 100)

/-- Art. 64I: las motocicletas eléctricas y los vehículos de movilidad personal "No podrán circular por la
red vial estatal, vías perimetrales, autopistas". -/
def micromovilidadPuedeCircular (redEstatal perimetral autopista viaRestringida : Bool) : Bool :=
  !(redEstatal || perimetral || autopista || viaRestringida)

/-! ## Arts. 181, 181.1 y 196C: cinturón, playas y niños -/

/-- Art. 181: "el uso del cinturón de seguridad será obligatorio para todos los ocupantes".

Art. 196C: quien lleva niños en vehículos particulares debe usar "sistemas de retención infantil
debidamente homologados". La edad y la talla las fija el reglamento. -/
def viajeSeguro (todosConCinturon llevaNinios vehiculoParticular retencionHomologada : Bool) : Bool :=
  todosConCinturon && (!(llevaNinios && vehiculoParticular) || retencionHomologada)

/-- Art. 181.1: "Se prohíbe el ingreso, circulación, permanencia o estacionamiento de vehículos terrestres
a motor" en la playa de mar, la arena y las dunas. Se exceptúan emergencias, rescate, seguridad y otras
actividades públicas "expresamente autorizadas por la autoridad competente". Es contravención del COIP
(Art. 388, tercera clase): la multa sale de allí, en porcentaje del salario básico. -/
def multaPorEntrarALaPlaya (aMotor actividadExceptuada : Bool) : Option Nat :=
  if aMotor && !actividadExceptuada then multaPorClase 3 else none

/-- Entrar en carro a la playa cuesta el 40 % de un salario básico: US$ 192,80 con el de US$ 482. -/
example : (multaPorEntrarALaPlaya true false).map (usd 482 * · / 100) = some 19280 := by decide

/-! ## Arts. 214C a 214E: vehículos eléctricos -/

/-- Art. 214C: los vehículos "ciento por ciento eléctricos o de cero emisiones estarán exentos de las medidas de
restricción a la circulación vehicular", salvo las dictadas "por razones de seguridad o emergencia." -/
def restriccionAplica (electricoOCeroEmisiones porSeguridadOEmergencia : Bool) : Bool :=
  !electricoOCeroEmisiones || porSeguridadOEmergencia

/-- Art. 214D: los vehículos "ciento por ciento eléctricos o de cero emisiones tendrán gratuidad en el uso de
los espacios de parqueo público tarifados". Un vehículo de hidrógeno también entra. -/
def tarifaDeParqueo (tarifa : Nat) (electricoOCeroEmisiones : Bool) : Nat :=
  if electricoOCeroEmisiones then 0 else tarifa

example : restriccionAplica true false = false ∧ restriccionAplica true true = true ∧
    tarifaDeParqueo 100 true = 0 ∧ tarifaDeParqueo 100 false = 100 := by decide

/-- Art. 214E: se reserva "un porcentaje mínimo del 2% del total de plazas de parqueo habilitados, para el
uso preferencial de vehículos eléctricos". Es un mínimo, así que se compara sin redondear (I-2227). -/
def plazasElectricasSuficientes (reservadas total : Nat) : Bool := alMenos 2 100 reservadas total

/-- Con una plaza basta hasta las cincuenta; la número 51 obliga a reservar dos. -/
theorem una_plaza_hasta_cincuenta (t : Nat) : plazasElectricasSuficientes 1 t = true ↔ t ≤ 50 := by
  simp only [plazasElectricasSuficientes, alMenos, decide_eq_true_eq]
  omega

/-- Todo parqueadero, por pequeño que sea, debe reservar al menos una. -/
theorem ninguna_nunca_basta (t : Nat) (h : 0 < t) : plazasElectricasSuficientes 0 t = false := by
  simp only [plazasElectricasSuficientes, alMenos, decide_eq_false_iff_not]
  omega

/-! ## Art. 209: auditores viales -/

/-- Art. 209: "Los auditores viales serán ingenieros civiles con experiencia en construcción o fiscalización
de vías públicas", acreditados ante el ministerio, "sin que el tiempo de experiencia solicitada sea
inferior a 5 años". -/
def puedeSerAuditorVial (ingenieroCivil acreditado : Bool) (aniosDeExperiencia : Nat) : Bool :=
  ingenieroCivil && acreditado && decide (5 ≤ aniosDeExperiencia)

end LeyesEcuador.Transito
