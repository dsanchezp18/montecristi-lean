import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.Constitucion.Garantias

/-!
# Actuaciones previas, medidas cautelares y prueba (Código Orgánico Administrativo, Arts. 178 a 200)

Autor: Daniel Sánchez

Lo que la administración puede hacer antes y durante un procedimiento: investigar por un tiempo
limitado, tomar medidas provisionales y cautelares, y abrir la prueba. También quién tiene que
probar qué.

El límite más fuerte es el del Art. 179: si en seis meses desde que ordenó investigar no notifica el
inicio, pierde la potestad de sancionar o de determinar.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha sumarMeses)

/-! ## Arts. 178 y 179: actuaciones previas -/

/-- Art. 178: la persona da su criterio sobre los hallazgos "dentro de los diez días posteriores a su
notificación, que podrán prorrogarse hasta por cinco días más, a petición de la persona
interesada". Días para responder; nadie prorroga sin que se lo pidan. -/
def diasParaElCriterio (prorrogaPedida : Bool) (prorrogaConcedida : Nat) : Nat :=
  if prorrogaPedida then 10 + min 5 prorrogaConcedida else 10

theorem criterio_entre_diez_y_quince (p : Bool) (n : Nat) :
    10 ≤ diasParaElCriterio p n ∧ diasParaElCriterio p n ≤ 15 := by
  cases p <;> simp only [diasParaElCriterio, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- Art. 179: la decisión de inicio se notifica "en el plazo de seis meses contados desde el acto
administrativo con el que se ordenan las actuaciones previas, a cuyo término caduca el ejercicio de
la potestad pública sancionadora, determinadora o cualquier otra, de carácter gravoso".
`notificacionDelInicio` es la fecha en que se notificó, si se notificó. -/
def potestadCaducada (feriados : List Fecha) (ordenDeActuacionesPrevias : Fecha)
    (notificacionDelInicio : Option Fecha) (hoy : Fecha) : Bool :=
  let fin := ultimoDiaDelPlazo feriados ordenDeActuacionesPrevias 6
  !((notificacionDelInicio.getD hoy).noDespues fin)

/-- Lo que cuenta es la notificación: un inicio decidido a tiempo y notificado tarde ya caducó. -/
theorem notificar_tarde_caduca (fs : List Fecha) (orden notif hoy : Fecha)
    (h : notif.noDespues (ultimoDiaDelPlazo fs orden 6) = false) :
    potestadCaducada fs orden (some notif) hoy = true := by
  simp [potestadCaducada, h]

/-- Ordenadas el lunes 5 de enero de 2026, el inicio se puede notificar hasta el 6 de julio. -/
example : potestadCaducada [] ⟨2026, 1, 5⟩ (some ⟨2026, 7, 6⟩) ⟨2026, 8, 1⟩ = false ∧
    potestadCaducada [] ⟨2026, 1, 5⟩ (some ⟨2026, 7, 7⟩) ⟨2026, 8, 1⟩ = true ∧
    potestadCaducada [] ⟨2026, 1, 5⟩ none ⟨2026, 7, 6⟩ = false := by decide

/-! ## Arts. 180 a 182 y 189 a 192: medidas -/

/-- Medidas de los Arts. 180 y 189, que son las mismas nueve. -/
inductive MedidaCautelar where
  | secuestro
  | retencion
  | prohibicionDeEnajenar
  | clausura
  | suspensionDeLaActividad
  | retiroDeProductosODocumentos
  | desalojo
  | restriccionDeAcceso
  | otraPrevistaEnLaLey
  deriving Repr, DecidableEq

/-- Derecho del Art. 66 de la Constitución que la medida toca. -/
inductive DerechoTocado where
  /-- Numeral 14: transitar y salir del país. -/
  | transito
  /-- Numeral 19: datos personales. -/
  | datosPersonales
  /-- Numeral 22: domicilio. -/
  | domicilio
  | otro
  deriving Repr, DecidableEq

/-- Arts. 180 y 189: "Las medidas contempladas en los numerales 14, 19 y 22 del artículo 66 de la
Constitución de la República, que requieren autorización judicial, únicamente pueden ser ordenadas
por autoridad competente." -/
def pideOrdenJudicial : DerechoTocado → Bool
  | .transito | .datosPersonales | .domicilio => true
  | .otro => false

/-- Entrar a un domicilio para cumplir una medida administrativa exige la orden del juez que pide la
Constitución, salvo autorización o flagrancia (Art. 66, numeral 22). -/
theorem domicilio_como_en_la_constitucion (orden : Bool) :
    pideOrdenJudicial .domicilio = true ∧
      Constitucion.ingresoAlDomicilioPermitido false orden false = orden := by
  cases orden <;> decide

/-- Condiciones de una medida provisional, antes de iniciar el procedimiento. -/
structure MedidaProvisional where
  laLeyLaPermite : Bool
  urgente : Bool
  necesariaYProporcionada : Bool
  /-- La motivación no se funda en meras afirmaciones. -/
  motivadaConHechos : Bool
  /-- Viola derechos constitucionales o puede causar un perjuicio de difícil o imposible
  reparación. -/
  prohibidaPorElArt182 : Bool
  deriving Repr, DecidableEq

/-- Art. 181: proceden "cuando la ley lo permita" y si concurren "Que se trate de una medida
urgente", "Que sea necesaria y proporcionada" y "Que la motivación no se fundamente en meras
afirmaciones". Art. 182: no se pueden adoptar las que "impliquen violación de derechos amparados
constitucionalmente o que puedan causar perjuicio de difícil o imposible reparación a los
interesados". -/
def procedeMedidaProvisional (m : MedidaProvisional) : Bool :=
  m.laLeyLaPermite && m.urgente && m.necesariaYProporcionada && m.motivadaConHechos &&
    !m.prohibidaPorElArt182

/-- Art. 181: se confirman, modifican o levantan en la decisión de inicio, "término que no podrá ser
mayor a diez días desde su adopción". "Las medidas provisionales ordenadas quedan sin efecto si no
se inicia el procedimiento en el término previsto en el párrafo anterior o si la resolución de
iniciación no contiene un pronunciamiento expreso acerca de las mismas."
`elInicioLaConfirmaOModifica` es falso si la decisión de inicio calla y también si la levanta. -/
def medidaProvisionalSigue (cal : COGEP.Calendario) (adopcion hoy : Nat) (inicio : Option Nat)
    (elInicioLaConfirmaOModifica : Bool) : Bool :=
  match inicio with
  | some i =>
    (decide (i ≤ adopcion) || COGEP.enTermino cal 10 adopcion i) && elInicioLaConfirmaOModifica
  | none => decide (hoy ≤ adopcion) || COGEP.enTermino cal 10 adopcion hoy

/-- Una clausura provisional ordenada un lunes cae el martes de dos semanas después si no se inició
el procedimiento, y cae también si el inicio no la menciona o la levanta. -/
example : medidaProvisionalSigue (COGEP.semanaHabil []) 0 14 none false = true ∧
    medidaProvisionalSigue (COGEP.semanaHabil []) 0 15 none false = false ∧
    medidaProvisionalSigue (COGEP.semanaHabil []) 0 60 (some 14) true = true ∧
    medidaProvisionalSigue (COGEP.semanaHabil []) 0 60 (some 14) false = false := by decide

/-- Art. 190: iniciado el procedimiento, caben medidas cautelares "proporcionales y oportunas" si
"existen elementos de juicio suficientes para ello". Art. 191: "La caducidad del procedimiento
extingue la medida cautelar previamente adoptada." -/
def medidaCautelarSigue (elementosSuficientes proporcional procedimientoCaducado revocada : Bool) :
    Bool :=
  elementosSuficientes && proporcional && !procedimientoCaducado && !revocada

theorem caducidad_levanta_la_medida (e p r : Bool) : medidaCautelarSigue e p true r = false := by
  simp [medidaCautelarSigue]

/-! ## Arts. 194 a 200: prueba -/

/-- Cuándo se presenta la prueba. -/
structure PruebaOfrecida where
  /-- Se aportó o anunció en la primera comparecencia. -/
  anunciadaAlInicio : Bool
  /-- La persona no la conocía o no pudo disponer de ella. -/
  desconocidaONoDisponible : Bool
  antesDeLaResolucion : Bool
  /-- La administración aceptó la prueba no anunciada. -/
  aceptada : Bool
  deriving Repr, DecidableEq

/-- Art. 194: "La prueba será aportada por la persona interesada en su primera comparecencia". Se
puede pedir prueba no anunciada "hasta antes de la resolución, siempre que se acredite que no fue de
conocimiento de la persona interesada o que, habiéndola conocido, no pudo disponer de la misma". "La
administración pública podrá aceptar o no esta solicitud." -/
def pruebaAdmisible (p : PruebaOfrecida) : Bool :=
  p.anunciadaAlInicio || (p.desconocidaONoDisponible && p.antesDeLaResolucion && p.aceptada)

/-- Art. 194: la prueba no anunciada se practica "en un término de cinco días", y si no hay período
previsto se abre uno "de no más de treinta días". -/
def terminoDePruebaNueva : Nat := 5
def periodoDePruebaValido (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Quién debe probar. -/
inductive QuienPrueba where
  | administracion
  | personaInteresada
  deriving Repr, DecidableEq

/-- Art. 195: cuando la situación de la persona "pueda ser agravada con la resolución de la
administración pública", y en particular al sancionar o determinar responsabilidades, "la carga de
la prueba le corresponde a la administración pública". "En todos los demás casos la carga de la
prueba le corresponde a la persona interesada." -/
def cargaDeLaPrueba (puedeAgravarSuSituacion : Bool) : QuienPrueba :=
  if puedeAgravarSuSituacion then .administracion else .personaInteresada

/-- Hechos cuya prueba se podría pedir a la persona. -/
inductive HechoAProbar where
  | positivo
  | negativo
  | inocencia
  | fisicamenteImposible
  deriving Repr, DecidableEq

/-- Art. 195: no se exigirá "la demostración de hechos negativos, la ausencia de responsabilidad, su
inocencia o cualquier otra forma de prueba ilógica o físicamente imposible". -/
def puedeExigirsePrueba (puedeAgravarSuSituacion : Bool) (h : HechoAProbar) : Bool :=
  decide (cargaDeLaPrueba puedeAgravarSuSituacion = .personaInteresada) && decide (h = .positivo)

/-- Nadie tiene que demostrar su inocencia, ni siquiera donde la carga es suya. -/
theorem inocencia_no_se_prueba (b : Bool) : puedeExigirsePrueba b .inocencia = false := by
  cases b <;> decide

/-- Art. 196: la prueba de la administración "únicamente tendrá valor, si la persona interesada ha
tenido la oportunidad de contradecirla". Art. 199: se admite cualquier medio "con excepción de la
declaración de parte de los servidores públicos". -/
def pruebaDeLaAdministracionVale (pudoContradecirse esDeclaracionDeParteDeServidor : Bool) : Bool :=
  pudoContradecirse && !esDeclaracionDeParteDeServidor

/-- Art. 200: los gastos "son de cargo del solicitante", salvo "las pruebas solicitadas por la
persona interesada que estén en poder de la misma administración pública". Lo que paga la persona
por una prueba de costo `costo`. -/
def gastoDeLaPersona (laPidioLaPersona estaEnPoderDeLaAdministracion : Bool) (costo : Nat) : Nat :=
  if laPidioLaPersona && !estaEnPoderDeLaAdministracion then costo else 0

example : gastoDeLaPersona true true 5000 = 0 ∧ gastoDeLaPersona true false 5000 = 5000 := by
  decide

end LeyesEcuador.COA
