import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion

/-!
# Notificación (Código Orgánico Administrativo, Arts. 164 a 174)

Autor: Daniel Sánchez

Cómo se notifica un acto administrativo: en persona, por boletas, por la prensa o la radio, a una
comunidad y en el lugar que la persona señaló; y desde qué día se la tiene por notificada.

El módulo compara estas reglas con la citación judicial del COGEP. La administración notifica con
dos boletas o dos publicaciones donde el juzgado necesita tres.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 164 a 166: personal, electrónica y por boletas -/

/-- Medios de notificación. -/
inductive MedioDeNotificacion where
  | personal
  | boleta
  | medioDeComunicacion
  /-- Correo electrónico u otro medio que deja constancia. -/
  | otroConConstancia
  deriving Repr, DecidableEq

/-- Art. 164: "La notificación de la primera actuación de las administraciones públicas se realizará
personalmente, por boleta o a través del medio de comunicación, ordenado por estas." Las demás se
practican "por cualquier medio, físico o digital, que permita tener constancia de la transmisión y
recepción de su contenido". La lista de la primera actuación es cerrada, así que un correo no basta
(I-2031). -/
def medioValido (primeraActuacion : Bool) : MedioDeNotificacion → Bool
  | .personal | .boleta | .medioDeComunicacion => true
  | .otroConConstancia => !primeraActuacion

/-- El primer aviso no puede llegar solo por correo electrónico
(I-2031). -/
theorem primera_actuacion_no_por_correo :
    medioValido true .otroConConstancia = false ∧ medioValido false .otroConConstancia = true :=
  ⟨rfl, rfl⟩

/-- Art. 165: la notificación personal consta con "La recepción del acto administrativo que la
persona interesada otorgue a través de cualquier medio físico o digital" o con su negativa "a
recibir la notificación física, mediante la intervención de un testigo y el notificador". -/
def constanciaPersonalValida (otorgoLaRecepcion seNego intervinoTestigo
    intervinoNotificador : Bool) : Bool :=
  otorgoLaRecepcion || (seNego && intervinoTestigo && intervinoNotificador)

/-- La negativa que nadie atestigua no notifica. -/
example : constanciaPersonalValida false true true true = true ∧
    constanciaPersonalValida false true false true = false := by decide

/-- Lo que consta en el procedimiento sobre una notificación electrónica. -/
structure ConstanciaElectronica where
  transmisionYRecepcion : Bool
  fechaYHora : Bool
  contenidoIntegro : Bool
  identificaRemitenteYDestinatario : Bool
  deriving Repr, DecidableEq

/-- Art. 165: "La notificación a través de medios electrónicos es válida y produce efectos, siempre
que exista constancia en el procedimiento, por cualquier medio, de la transmisión y recepción de la
notificación, de su fecha y hora, del contenido íntegro de la comunicación y se identifique
fidedignamente al remitente y al destinatario." Vale para las actuaciones posteriores a la primera
(I-2031). -/
def notificacionElectronicaValida (primeraActuacion : Bool) (c : ConstanciaElectronica) : Bool :=
  medioValido primeraActuacion .otroConConstancia && c.transmisionYRecepcion && c.fechaYHora &&
    c.contenidoIntegro && c.identificaRemitenteYDestinatario

/-- Un correo con todas las constancias notifica una actuación posterior y no la primera. Sin prueba
de que se recibió, tampoco notifica la posterior. -/
example : notificacionElectronicaValida false ⟨true, true, true, true⟩ = true ∧
    notificacionElectronicaValida true ⟨true, true, true, true⟩ = false ∧
    notificacionElectronicaValida false ⟨false, true, true, true⟩ = false := by decide

/-- Art. 166: si no se encuentra a la persona, se la notifica "por medio de dos boletas que se
entregarán en días distintos en su domicilio o residencia a cualquier persona de la familia". Las
actuaciones posteriores, "mediante una sola boleta, en caso de que la persona interesada haya fijado
su domicilio de conformidad con este Código". `dias` son los días de entrega. -/
def notificacionPorBoletasValida (primeraActuacion domicilioFijado : Bool) (dias : List Nat) :
    Bool :=
  if primeraActuacion || !domicilioFijado then decide (2 ≤ dias.eraseDups.length)
  else decide (1 ≤ dias.length)

/-- Dos boletas el mismo día no valen; en días distintos, aunque no sean seguidos, sí. -/
example : notificacionPorBoletasValida true false [5, 5] = false ∧
    notificacionPorBoletasValida true false [5, 9] = true ∧
    notificacionPorBoletasValida false true [5] = true ∧
    notificacionPorBoletasValida false false [5] = false := by decide

/-- Dos boletas en días separados notifican un acto administrativo y no citan en un juicio, que pide
tres en días seguidos (COGEP, Art. 55). -/
theorem boletas_de_la_administracion_no_citan :
    notificacionPorBoletasValida true false [5, 9] = true ∧
      COGEP.citacionPorBoletasValida [5, 9] = false := by decide

/-! ## Arts. 167 y 168: por un medio de comunicación -/

/-- Supuestos del Art. 167. -/
inductive SupuestoDePrensa where
  | personasDesconocidas
  | pluralidadIndeterminada
  /-- Adicional a la notificación individual. -/
  | notificacionIndividualInsuficiente
  | concursoPublico
  | seIgnoraElLugar
  | autorizadaPorLey
  deriving Repr, DecidableEq

/-- Art. 167: la notificación por un medio de comunicación "es nula cuando la administración pública
tiene o puede tener, por cualquier mecanismo legal, acceso a la identificación del domicilio de la
persona interesada o es posible practicar la notificación por los medios previstos".

Esa nulidad se aplica a cuando se notifica así porque no se encontró a la persona (números 1 y 5).
En los otros cuatro supuestos el propio artículo manda publicar aunque haya domicilios conocidos
(I-2010). -/
def notificacionPorPrensaValida (s : Option SupuestoDePrensa) (domicilioAccesible : Bool) : Bool :=
  match s with
  | none => false
  | some .personasDesconocidas | some .seIgnoraElLugar => !domicilioAccesible
  | some _ => true

/-- Decir que se ignora el domicilio no basta si la administración lo puede averiguar. -/
theorem ignorar_lo_averiguable_anula :
    notificacionPorPrensaValida (some .seIgnoraElLugar) true = false := rfl

/-- Art. 168, número 1: "Publicaciones que se realizarán en dos fechas distintas". Y "Serán nulas las
publicaciones que contengan un extracto del acto administrativo." -/
def publicacionesDelActoValidas (fechas : List Nat) (textoCompleto : Bool) : Bool :=
  decide (2 ≤ fechas.eraseDups.length) && textoCompleto

/-- Art. 168, número 2: "Mensajes que se transmitirán en dos fechas distintas, por lo menos tres
veces al día, en una radiodifusora de la localidad, en un horario de seis a veintidós horas". La
radio se usa cuando "este sea el principal medio de comunicación del lugar". Los mensajes fuera de
horario no cuentan. -/
def mensajesRadialesDelActoValidos (fechas : List Nat) (mensajes : List COGEP.MensajeRadial)
    (radioEsElPrincipalMedio : Bool) : Bool :=
  radioEsElPrincipalMedio && decide (2 ≤ fechas.eraseDups.length) &&
    fechas.all fun d =>
      decide (3 ≤ (mensajes.filter fun m => m.dia == d && 6 ≤ m.hora && m.hora ≤ 22).length)

example : mensajesRadialesDelActoValidos [1, 4]
      ([1, 4].flatMap fun d => [⟨d, 7⟩, ⟨d, 12⟩, ⟨d, 20⟩]) true = true ∧
    mensajesRadialesDelActoValidos [1, 4]
      ([1, 4].flatMap fun d => [⟨d, 5⟩, ⟨d, 12⟩, ⟨d, 20⟩]) true = false := by decide

/-- Dos fechas bastan aquí; en un juicio son tres (COGEP, Art. 56). -/
theorem prensa_dos_fechas_contra_tres :
    publicacionesDelActoValidas [1, 4] true = true ∧ COGEP.publicacionesValidas [1, 4] = false := by
  decide

/-- Art. 168: "El acto administrativo se considera notificado, transcurridos diez días después de su
publicación." Se cuentan desde la última y como hábiles (I-2003). La persona está notificada el día
`hoy`. -/
def notificadoPorPrensa (cal : COGEP.Calendario) (ultimaPublicacion hoy : Nat) : Bool :=
  decide (ultimaPublicacion < hoy) && !COGEP.enTermino cal 10 ultimaPublicacion hoy

/-- Publicado por última vez un lunes, se tiene por notificado el martes de dos semanas después. -/
example : notificadoPorPrensa (COGEP.semanaHabil []) 0 14 = false ∧
    notificadoPorPrensa (COGEP.semanaHabil []) 0 15 = true := by decide

/-! ## Art. 170: comunidades -/

/-- Art. 170: a las comunidades no organizadas como persona jurídica se las notifica "a tres miembros
de la comunidad que sean reconocidos como sus dirigentes y por carteles que se fijarán en los
lugares más frecuentados", y "se entregará copias en el idioma de la comunidad en la que se realiza
la diligencia". -/
def notificacionAComunidadValida (dirigentes : Nat) (carteles copiasEnSuIdioma : Bool) : Bool :=
  decide (3 ≤ dirigentes) && carteles && copiasEnSuIdioma

/-- Es la misma regla con que un juzgado cita a una comunidad (COGEP, Art. 59). -/
theorem comunidad_igual_que_en_juicio (d : Nat) (c i : Bool) :
    notificacionAComunidadValida d c i = COGEP.citacionAComunidadValida d c i := rfl

/-! ## Arts. 172 y 173: lugar señalado y término -/

/-- Lugares que la persona puede señalar. -/
inductive LugarSenalado where
  | correoElectronico
  /-- Casilla judicial y si está donde se tramita el procedimiento. -/
  | casillaJudicial (enElLugarDelTramite : Bool)
  /-- Casilla postal y si la entidad habilitó correo certificado. -/
  | casillaPostal (sistemaHabilitado : Bool)
  | sedeDeLaAdministracion
  deriving Repr, DecidableEq

/-- Art. 172: son idóneos un correo electrónico habilitado; "Una casilla judicial ubicada en el lugar
en el que se tramita el procedimiento administrativo"; una casilla postal "únicamente, en los casos
en que la administración pública haya habilitado previamente un sistema de notificación por correo
certificado"; y la misma sede. -/
def lugarIdoneo : LugarSenalado → Bool
  | .correoElectronico | .sedeDeLaAdministracion => true
  | .casillaJudicial enElLugar => enElLugar
  | .casillaPostal habilitado => habilitado

/-- Art. 172, número 4: en la sede, el acto "se entenderá notificado a los tres días de que el órgano
competente lo haya puesto a disposición de la persona interesada". Primer día en que ya está
notificada, con días hábiles (I-2003). -/
def notificadoEnLaSede (cal : COGEP.Calendario) (puestoADisposicion hoy : Nat) : Bool :=
  decide (puestoADisposicion < hoy) && !COGEP.enTermino cal 2 puestoADisposicion hoy

/-- Puesto a disposición un viernes, se entiende notificado el miércoles. -/
example : notificadoEnLaSede (COGEP.semanaHabil []) 4 8 = false ∧
    notificadoEnLaSede (COGEP.semanaHabil []) 4 9 = true := by decide

/-- Art. 173: la notificación "se ordenará en el término máximo de tres días a partir de la fecha en
que se dictó". "El incumplimiento de este término no es causa que determine la invalidez de la
notificación". -/
def ordenDeNotificarATiempo (cal : COGEP.Calendario) (dictado orden : Nat) : Bool :=
  COGEP.enTermino cal 3 dictado orden

/-- La notificación tardía vale; lo que puede haber es responsabilidad de quien la demoró. -/
def notificacionTardiaVale (_ordenadaATiempo : Bool) : Bool := true

end LeyesEcuador.COA
