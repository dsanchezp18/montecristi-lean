import LeyesEcuador.LeySeguridadSocial.Jubilacion
import LeyesEcuador.LeySeguridadSocial.Salud

/-!
# Riesgos del trabajo, incapacidad, montepío, pensiones y régimen de transición (Ley de Seguridad Social)

Autor: Daniel Sánchez

Reglas con plazo, edad, porcentaje o requisito comprobable de los Arts. 156,
158, 170, 172, 187, 189 a 192, 194 a 196, 198, 200, 205, 211, 218, 226 a 228,
230, 236, 237 y 239.

Las edades son años cumplidos (I-801) y los hechos que califica el IESS (la
incapacidad, la convivencia, la carencia de recursos) llegan como datos. Los
montos van en centavos y los porcentajes se redondean hacia abajo (I-01).
-/

namespace LeyesEcuador.LeySeguridadSocial

/-! ## Arts. 156 y 158: riesgos del trabajo -/

/-- Art. 156: el seguro cubre "toda lesión corporal y todo estado mórbido
originado con ocasión o por consecuencia del trabajo que realiza el afiliado,
incluidos los que se originen durante los desplazamientos entre su domicilio y
lugar de trabajo." "No están amparados los accidentes que se originen por dolo
o imprudencia temeraria del afiliado, ni las enfermedades excluidas en el
Reglamento". -/
def riesgoDelTrabajoCubierto (conOcasionDelTrabajo enElTrayecto doloOImprudenciaTemeraria
    enfermedadExcluida : Bool) : Bool :=
  (conOcasionDelTrabajo || enElTrayecto) && !doloOImprudenciaTemeraria && !enfermedadExcluida

/-- Art. 158: al trabajador asegurado "se les pagará el cien por ciento (100%)
de su remuneración el primer mes". Lo que paga el patrono por los meses de
baja: solo el primero. -/
def pagoPatronalPorRiesgo (remuneracionMensual : Centavos) (mesesDeBaja : Nat) : Centavos :=
  if mesesDeBaja = 0 then 0 else remuneracionMensual

theorem patrono_paga_solo_el_primer_mes (r : Centavos) {m : Nat} (h : 0 < m) :
    pagoPatronalPorRiesgo r m = r := by
  simp [pagoPatronalPorRiesgo, Nat.pos_iff_ne_zero.mp h]

/-! ## Arts. 170, 172 y 226 a 228: qué régimen se aplica a cada afiliado -/

/-- Régimen de un afiliado según su edad a la vigencia de la ley. -/
inductive RegimenDePensiones where
  /-- Capítulo Dos del Título VI: con derecho a jubilación o de cincuenta años o más. -/
  | transicionConDerecho
  /-- Capítulo Tres del Título VI: de cuarenta a cuarenta y nueve años sin opción. -/
  | transicionCuarentaACuarentaYNueve
  /-- Régimen mixto de los Títulos I a V del Libro Segundo. -/
  | mixto
  deriving Repr, DecidableEq

/-- Art. 226: quien "hubieren completado todos los requisitos para acreditar
derecho a jubilación ordinaria de vejez" sigue el Capítulo Dos. Art. 227: lo
mismo quien tenía "cincuenta (50) o más años de edad". Art. 228: quien tenía
"cuarenta (40) o más años de edad" sigue el Capítulo Tres, "salvo que optaren
por el régimen mixto" "dentro del plazo de ciento ochenta (180) días". Art. 172:
el régimen mixto comprende a los "menores de cuarenta (40) años de edad a la
fecha de vigencia de la presente Ley" "y a las personas de cualquier edad que, con
posterioridad a la fecha de aplicación de este sistema de pensiones, ingresaren por
primera vez al mercado de trabajo". Los Arts. 226 a 228 son solo para quien ya estaba
afiliado. `diasHastaLaOpcion` es `none` si no optó. -/
def regimenDePensiones (yaAfiliadoALaVigencia requisitosCompletos : Bool) (edadALaVigencia : Nat)
    (diasHastaLaOpcion : Option Nat) : RegimenDePensiones :=
  if !yaAfiliadoALaVigencia then .mixto
  else if requisitosCompletos || 50 ≤ edadALaVigencia then .transicionConDerecho
  else if 40 ≤ edadALaVigencia then
    match diasHastaLaOpcion with
    | some d => if d ≤ 180 then .mixto else .transicionCuarentaACuarentaYNueve
    | none => .transicionCuarentaACuarentaYNueve
  else .mixto

example : regimenDePensiones true false 45 (some 180) = .mixto := rfl
example : regimenDePensiones true false 45 (some 181) = .transicionCuarentaACuarentaYNueve := rfl
example : regimenDePensiones true false 39 none = .mixto := rfl
example : regimenDePensiones false false 45 none = .mixto := rfl

/-- Art. 170: la cesantía se cubre con póliza de seguro colectivo (literal a)
para los "menores de cuarenta (40) años" y quienes de cuarenta a cuarenta y
nueve "ejerciten la opción por el sistema mixto"; los demás, por la prestación
de los Arts. 283 y 284 (literal b). Es la misma división del régimen de
pensiones. -/
def cesantiaPorPoliza (yaAfiliadoALaVigencia requisitosCompletos : Bool) (edadALaVigencia : Nat)
    (diasHastaLaOpcion : Option Nat) : Bool :=
  regimenDePensiones yaAfiliadoALaVigencia requisitosCompletos edadALaVigencia diasHastaLaOpcion == .mixto

/-! ## Art. 187: inactividad compensada -/

/-- Art. 187: los períodos en que el afiliado percibió subsidios "se registran
como tiempo trabajado para el cálculo de los tiempos de aportación". -/
def tiempoDeAportacion (mesesTrabajados mesesConSubsidio : Nat) : Nat :=
  mesesTrabajados + mesesConSubsidio

/-! ## Arts. 189 a 192: subsidio transitorio por incapacidad -/

/-- Art. 189, literal a: "El asegurado registre no menos de sesenta (60)
imposiciones mensuales, de las cuales no menos de seis (6) deberán ser
inmediatamente anteriores a la incapacidad". Los literales b a d llegan
calificados. -/
def derechoSubsidioTransitorio (imposiciones imposicionesInmediatas : Nat)
    (literalesBaD : Bool) : Bool :=
  60 ≤ imposiciones && 6 ≤ imposicionesInmediatas && literalesBaD

/-- Art. 189: la duración del subsidio "no podrá exceder de un plazo máximo de
un (1) año". -/
def subsidioTransitorioVigente (mesesDesdeLaIncapacidad : Nat) : Bool :=
  mesesDesdeLaIncapacidad < 12

/-- Art. 190: no son contingencias de incapacidad total las que se originaren
en embriaguez, drogas sin "prescripción suscrita por médico especialista",
lesiones intencionales o autoinfligidas, "Intento de suicidio" o delito
intencional "según sentencia judicial ejecutoriada". -/
structure CausaDeIncapacidad where
  embriaguez : Bool
  drogaSinPrescripcion : Bool
  lesionIntencional : Bool
  intentoDeSuicidio : Bool
  delitoConSentencia : Bool
  deriving Repr, DecidableEq

def incapacidadCubierta (c : CausaDeIncapacidad) : Bool :=
  !(c.embriaguez || c.drogaSinPrescripcion || c.lesionIntencional || c.intentoDeSuicidio ||
    c.delitoConSentencia)

/-- Art. 191: "El incumplimiento de este requisito traerá consigo la inmediata
suspensión de la prestación." "El subsidio dejará de entregarse al
beneficiario si de los exámenes médicos se concluye que ha cesado la
incapacidad." -/
def subsidioSeSigueEntregando (asisteAExamenes incapacidadCesada : Bool) : Bool :=
  asisteAExamenes && !incapacidadCesada

/-- Art. 192: si la incapacidad "subsistiera hasta el cumplimiento de la edad
mínima para jubilación ordinaria de vejez", el afiliado puede pedir su
calificación como invalidez total. La edad mínima es la del Art. 185. -/
def puedePedirInvalidezTotal (incapacidadSubsiste : Bool) (edad : Nat) : Bool :=
  incapacidadSubsiste && 60 ≤ edad

/-- Con sesenta años la edad es la misma que abre la jubilación ordinaria con
trescientas sesenta imposiciones. -/
theorem misma_edad_que_el_185 (i : Nat) (h : 360 ≤ i) :
    puedePedirInvalidezTotal true 60 = derechoJubilacionOrdinaria 60 i := by
  simp [puedePedirInvalidezTotal, derechoJubilacionOrdinaria, h]

/-! ## Arts. 194 a 196 y 198: montepío y funerales -/

/-- Quien pide la pensión de viudez. -/
inductive SolicitanteDeViudez where
  | conyuge
  | conviviente
  deriving Repr, DecidableEq

/-- Art. 194: el conviviente acredita derecho si convivió "por más de dos (2)
años inmediatamente anteriores a la muerte" o, sin esos dos años, con "hijo o
hijos comunes". "No tendrá derecho a pensión de viudez el cónyuge del
beneficiario de jubilación de vejez por edad avanzada, si la muerte de éste
acaeciere antes de cumplirse un (1) año de la celebración del enlace." "No
habrá derecho a pensión de viudez si más de una persona acredita ante el IESS
su condición de conviviente". "Perderá el derecho a pensión de viudez quien
contrajera segundas nupcias o entrare en nueva unión libre." -/
def derechoAViudez (s : SolicitanteDeViudez) (mesesDeConvivencia : Nat) (hijosComunes : Bool)
    (causanteEnEdadAvanzada : Bool) (mesesDeMatrimonio : Nat) (convivientesQueAcreditan : Nat)
    (nuevaUnion : Bool) : Bool :=
  !nuevaUnion &&
    match s with
    | .conyuge => !(causanteEnEdadAvanzada && mesesDeMatrimonio < 12)
    | .conviviente =>
      convivientesQueAcreditan ≤ 1 && (24 < mesesDeConvivencia || hijosComunes)

example : derechoAViudez .conviviente 24 false false 0 1 false = false := rfl
example : derechoAViudez .conviviente 25 false false 0 1 false = true := rfl
example : derechoAViudez .conviviente 30 true false 0 2 false = false := rfl

/-- Art. 195: pensión de orfandad para cada hijo "hasta alcanzar los dieciocho
(18) años de edad" y para "el hijo o la hija de cualquier edad incapacitado
para el trabajo y que haya vivido a cargo del causante." Antes de cumplir
dieciocho, como en la cobertura de salud (I-814). -/
def derechoAOrfandad (edad : Nat) (incapacitadoYACargo : Bool) : Bool :=
  edad < 18 || incapacitadoYACargo

theorem orfandad_como_salud (e : Nat) : derechoAOrfandad e false = hijoCubierto e := by
  simp [derechoAOrfandad, hijoCubierto]

/-- Art. 196: "A falta de viuda o viudo, conviviente con derecho, e hijos,
tendrán derecho a montepío los padres del asegurado o jubilado fallecido,
siempre que hayan vivido a cargo del causante." -/
def padresConMontepio (hayViudoConvivienteOHijos padresACargo : Bool) : Bool :=
  !hayViudoConvivienteOHijos && padresACargo

/-- Art. 198: el subsidio para funerales es de los derechohabientes de montepío
por viudez y orfandad; "A falta de éstos, podrá reclamar el subsidio la persona
que demostrare ante el IESS haber cancelado los costos del funeral." -/
def reclamaSubsidioDeFunerales (esDerechohabiente hayDerechohabientes pagoElFuneral : Bool) :
    Bool :=
  esDerechohabiente || (!hayDerechohabientes && pagoElFuneral)

/-! ## Arts. 200 y 230: base de cálculo -/

/-- Art. 200: para el afiliado del Art. 178 "habrá una mejora del cincuenta por
ciento (50%) sobre las remuneraciones imponibles que hubieren quedado
registradas en el régimen solidario, a partir del momento en que ejerció su
derecho de opción, hasta el máximo imponible de dicho régimen." -/
def remuneracionMejoradaPorOpcion (registradaEnElSolidario maximoImponible : Centavos) :
    Centavos :=
  min (registradaEnElSolidario + porcentaje 50 registradaEnElSolidario) maximoImponible

theorem mejora_le_maximo (r m : Centavos) : remuneracionMejoradaPorOpcion r m ≤ m :=
  Nat.min_le_right _ _

/-- Art. 230: a los afiliados de cincuenta años o más se aplica la base del
artículo anterior, pero "podrá aplicarse la base de cálculo señalada en el
artículo 239, sin tomar en cuenta el límite máximo imponible al régimen
solidario, si esta última resultare más beneficiosa para el afiliado." -/
def baseTransicionConDerecho (baseDelArticuloAnterior baseDelArt239 : Centavos) : Centavos :=
  max baseDelArticuloAnterior baseDelArt239

/-- Art. 239: "Para los afiliados comprendidos en este régimen de transición no
regirá el límite del máximo imponible al régimen solidario, debiendo aportar por
la totalidad de sus remuneraciones imponibles." La remuneración que cuenta es la
entera, que nunca es menor que la del régimen solidario con tope. -/
def remuneracionImponibleTransicion (remuneracion : Centavos) : Centavos := remuneracion

theorem transicion_sin_tope (r t : Centavos) : min r t ≤ remuneracionImponibleTransicion r :=
  Nat.min_le_left r t

/-! ## Art. 205: prestación asistencial no contributiva -/

/-- Art. 205: es beneficiario quien carezca de recursos y "tenga setenta (70) o
más años de edad o, cualquiera sea su edad, esté incapacitado en forma absoluta
y permanente". Carece de recursos con "un ingreso total inferior al cincuenta
por ciento (50%) del salario mínimo de aportación", sin otras prestaciones del
IESS ni el bono u otro subsidio público. La cuantía es "la diferencia entre el
cincuenta por ciento (50%) del salario mínimo de aportación al Seguro Universal
Obligatorio de sus Afiliados y el ingreso total que perciba cada beneficiario".
-/
def prestacionAsistencial (edad : Nat) (incapacitadoAbsoluto otrasPrestacionesOBono : Bool)
    (ingreso salarioMinimoDeAportacion : Centavos) : Centavos :=
  if (70 ≤ edad || incapacitadoAbsoluto) && !otrasPrestacionesOBono &&
      ingreso < porcentaje 50 salarioMinimoDeAportacion then
    porcentaje 50 salarioMinimoDeAportacion - ingreso
  else 0

/-- Con la prestación, el ingreso llega justo a la mitad del salario mínimo de
aportación. -/
theorem asistencial_completa (e i s : Nat) (h : i < porcentaje 50 s) :
    i + prestacionAsistencial e true false i s = porcentaje 50 s := by
  unfold prestacionAsistencial
  simp only [Bool.or_true, Bool.not_false, Bool.and_true, decide_eq_true h,
    ite_true]
  show i + (porcentaje 50 s - i) = porcentaje 50 s
  omega

/-! ## Art. 211: reintegro de la cuenta individual -/

/-- Art. 211: se reintegran los fondos de la cuenta individual al afiliado
"incapacitado en forma absoluta y permanente para todo trabajo" que no tiene
la prestación del Art. 186, y al que "a la edad de setenta (70) años, no
hubiere configurado causal ordinaria de vejez o por edad avanzada." -/
def reintegroDeLaCuentaIndividual (incapacitadoSinArt186 : Bool) (edad : Nat)
    (tieneCausalDeVejez : Bool) : Bool :=
  incapacitadoSinArt186 || (70 ≤ edad && !tieneCausalDeVejez)

/-! ## Art. 218: invalidez en el régimen de ahorro -/

/-- Art. 218: la pensión de invalidez o el subsidio transitorio es "igual al
cuarenta y cinco por ciento (45%) del promedio mensual de las remuneraciones
imponibles actualizadas" de los cinco mejores años. El promedio llega
calculado. -/
def pensionInvalidezAhorro (promedioCincoMejores : Centavos) : Centavos :=
  porcentaje 45 promedioCincoMejores

/-- Es menos que la pensión de invalidez del régimen solidario, el 50 % de su
base (Art. 202, `tasaInvalidez`), sobre un mismo promedio. -/
theorem invalidez_ahorro_le_solidario (p : Nat) :
    pensionInvalidezAhorro p ≤ pension tasaInvalidez p := by
  show p * 45 / 100 ≤ p * 500 / 1000
  omega

/-! ## Arts. 236 y 237: pensiones adicionales y financiamiento -/

/-- Art. 236: la decimotercera pensión se paga "en el mes de diciembre y la
decimocuarta pensión, en el mes de abril o septiembre, según la Región". La ley
no dice qué mes toca a cada región; el modelo solo comprueba que sea uno de los
dos. -/
def mesDecimotercera : Nat := 12

def mesDecimocuartaValido (mes : Nat) : Bool := mes == 4 || mes == 9

/-- Art. 236, incisos agregados en diciembre de 2026: "el IESS recaudará la prima total de
aportación obligatoria personal y patronal establecida para los afiliados del sector
público y privado bajo relación de dependencia, sobre las decimotercera y decimocuarta
remuneraciones." La tasa no está en el artículo y entra como dato, en centésimas de punto. -/
def aporteSobreDecimos (tasaEnCentesimas decimosGravados : Centavos) : Centavos :=
  decimosGravados * tasaEnCentesimas / 10000

/-- Con un sueldo de US$ 500 y un básico de US$ 500, los dos décimos de un año suman US$ 1.000. Con
las tasas de 9,45 % y 11,15 %, el trabajador aporta US$ 94,50 más al año y el empleador US$ 111,50. -/
example : aporteSobreDecimos 945 (usd 1000) = 9450 ∧ aporteSobreDecimos 1115 (usd 1000) = 11150 := by
  decide

/-- Art. 236: "Las decimotercera y decimocuarta remuneraciones no se considerarán para la
determinación de la base de cálculo de las pensiones". Se aporta sobre los décimos, pero la base de la
pensión es la remuneración sin ellos. -/
def baseDePension (remuneracion _decimos : Centavos) : Centavos := remuneracion

/-- Con una tasa de al menos un punto, un décimo de un dólar o más paga aporte y no sube la base de
la pensión. -/
theorem decimos_aportan_sin_subir_la_pension (tasa remuneracion decimos : Nat) (ht : 100 ≤ tasa)
    (hd : 100 ≤ decimos) :
    0 < aporteSobreDecimos tasa decimos ∧
      baseDePension remuneracion decimos = baseDePension remuneracion 0 := by
  refine ⟨?_, rfl⟩
  have h : 100 * 100 ≤ decimos * tasa := Nat.mul_le_mul hd ht
  exact Nat.div_pos h (by decide)

/-- Art. 237: "el IESS cubrirá el sesenta por ciento (60%) de la pensión
respectiva y el Estado continuará financiando obligatoriamente el cuarenta por
ciento (40%) restante; pero, en cualquier circunstancia, el IESS otorgará la
prestación completa." El centavo que el redondeo deja va al Estado. -/
def parteDelIESS (pension : Centavos) : Centavos := porcentaje 60 pension

def parteDelEstado (pension : Centavos) : Centavos := pension - parteDelIESS pension

theorem partes_suman (p : Nat) : parteDelIESS p + parteDelEstado p = p := by
  show p * 60 / 100 + (p - p * 60 / 100) = p
  omega

end LeyesEcuador.LeySeguridadSocial
