import LeyesEcuador.Basico

/-!
# Ámbito, datos accesibles al público y datos sensibles (LOPDP, Arts. 2, 4 y 25)

Autor: Luis Reinoso

La Ley Orgánica de Protección de Datos Personales (R.O.-5S. 459, 26-V-2021) se aplica a todo
tratamiento de datos personales, salvo los siete casos del Art. 2. El último inciso del Art. 2
hace accesibles al público algunos datos de profesionales, comerciantes, socios y servidores
públicos, siempre que se refieran a su oficio o cargo. El Art. 4 define los datos sensibles y el
Art. 25 los pone entre las categorías especiales.

Aquí están los casos excluidos, qué datos hace públicos el Art. 2, cuáles son sensibles y cuáles
son de categoría especial. El teorema central dice que ningún dato que el Art. 2 hace público es
sensible: la voz o el rostro de un servidor público, usados para identificarlo, siguen protegidos.

El Art. 3 (ámbito territorial) está en `LopdpLegitimidad.lean`. Quedan sin regla que se pueda calcular el Art. 1
(objeto) y la cláusula abierta de los datos sensibles ("aquellos cuyo tratamiento indebido pueda dar origen a
discriminación"), que pide un juicio caso por caso (I-1803).

Las lecturas que el texto no fija son I-1801 a I-1803, I-1808 e I-1811 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

/-! ## Art. 2: casos a los que la ley no se aplica -/

/-- Art. 2: "La ley no será aplicable a:" los siete literales. -/
inductive Exclusion where
  /-- Literal a: "Personas naturales que utilicen estos datos en la realización de actividades
  familiares o domésticas". -/
  | familiarODomestica
  /-- Art. 2, literal b: "Personas fallecidas, sin perjuicio de lo establecido en el artículo 28 de la
  presente Ley". El Art. 28 trata de datos crediticios; las personas fallecidas están en el 27
  (I-1808). -/
  | personaFallecida
  /-- Literal c: "Datos anonimizados, en tanto no sea posible identificar a su titular". -/
  | anonimizados
  /-- Literal d: "Actividades periodísticas y otros contenidos editoriales". -/
  | periodistica
  /-- Literal e: datos "cuyo tratamiento se encuentre regulado en normativa especializada de igual o
  mayor jerarquía en materia de gestión de riesgos por desastres naturales; y, seguridad y defensa
  del Estado". Sin esa normativa no hay exclusión. -/
  | desastresOSeguridad
  /-- Literal f: datos para la prevención, investigación, detección o enjuiciamiento de infracciones
  penales o de ejecución de sanciones penales, si los tratan "los organismos estatales
  competentes en cumplimiento de sus funciones legales". -/
  | penal
  /-- Literal g: "Datos que identifican o hacen identificable a personas jurídicas." -/
  | personaJuridica
  deriving Repr, DecidableEq

/-- Art. 2: "La presente Ley se aplicará al tratamiento de datos personales contenidos en
cualquier tipo de soporte, automatizados o no". Se aplica si no concurre ninguna exclusión.
Que un caso concreto encaje en una exclusión (por ejemplo, si un proyecto es periodístico) lo
decide quien aplica la ley: el modelo lo recibe como dato (I-1802). -/
def seAplicaLaLey (exclusiones : List Exclusion) : Bool := exclusiones.isEmpty

/-- Literal c: "Tan pronto los datos dejen de estar disociados o de ser anónimos, su tratamiento
estará sujeto al cumplimiento de las obligaciones de esta Ley". Un dato anonimizado que vuelve a
identificar a su titular pierde la exclusión. -/
def exclusionPorAnonimizacion (sigueSiendoAnonimo : Bool) : List Exclusion :=
  if sigueSiendoAnonimo then [.anonimizados] else []

/-- Art. 2, literales e y f: aun excluidos, "deberá darse cumplimiento a los estándares internacionales
en la materia de derechos humanos y a los principios de esta Ley". Las demás exclusiones no lo dicen. -/
def exclusionConservaPrincipios : Exclusion → Bool
  | .desastresOSeguridad | .penal => true
  | _ => false

/-- Si los principios de la ley rigen un tratamiento: porque se aplica toda la ley, o porque todas las
exclusiones que concurren los conservan. -/
def rigenLosPrincipios (exclusiones : List Exclusion) : Bool :=
  exclusiones.all exclusionConservaPrincipios

/-- Donde se aplica la ley, rigen sus principios. -/
theorem ley_implica_principios (l : List Exclusion) (h : seAplicaLaLey l = true) :
    rigenLosPrincipios l = true := by
  cases l <;> simp_all [seAplicaLaLey, rigenLosPrincipios]

/-- Lo contrario no vale: una investigación penal está fuera de la ley y dentro de sus principios. Un
uso doméstico queda fuera de los dos. -/
example : seAplicaLaLey [.penal] = false ∧ rigenLosPrincipios [.penal] = true ∧
    rigenLosPrincipios [.familiarODomestica] = false := by decide

theorem reidentificado_vuelve_a_la_ley : seAplicaLaLey (exclusionPorAnonimizacion false) = true :=
  rfl

/-! ## Art. 4 y Art. 25: tipos de dato -/

/-- Los tipos de dato que nombran los Arts. 2, 4 y 25. -/
inductive TipoDato where
  -- Los cuatro datos de contacto del último inciso del Art. 2.
  | nombresYApellidos
  | funcionOPuesto
  | direccionPostalOElectronica
  | telefonoProfesional
  -- Los dos datos que el Art. 2 agrega para servidores públicos.
  | declaracionPatrimonial
  | remuneracion
  -- Los datos sensibles del Art. 4.
  | etnia
  | identidadDeGenero
  | identidadCultural
  | religion
  | ideologia
  | filiacionPolitica
  | pasadoJudicial
  | condicionMigratoria
  | orientacionSexual
  | salud
  | biometrico
  | genetico
  -- Solo en la definición sin título del Art. 4 (I-1811).
  | apatridaORefugiado
  -- El literal d del Art. 25.
  | relativoADiscapacidad
  /-- Cualquier otro dato personal: cédula, domicilio, teléfono personal, imagen sin uso de
  identificación, etc. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 4: "Datos sensibles: Datos relativos a: etnia, identidad de género, identidad cultural,
religión, ideología, filiación política, pasado judicial, condición migratoria, orientación
sexual, salud, datos biométricos, datos genéticos". Art. 4: otra definición, impresa sin título, repite
la lista y agrega los "datos relativos a las personas apátridas y refugiados que requieren protección
internacional"; se lee como parte de la misma (I-1811). La cláusula abierta que sigue
queda fuera del modelo (I-1803). -/
def esSensible : TipoDato → Bool
  | .etnia | .identidadDeGenero | .identidadCultural | .religion | .ideologia
  | .filiacionPolitica | .pasadoJudicial | .condicionMigratoria | .orientacionSexual
  | .salud | .biometrico | .genetico | .apatridaORefugiado => true
  | _ => false

/-- Art. 4: "Dato biométrico: Dato personal único, relativo a las características físicas o
fisiológicas, o conductas de una persona natural que permita o confirme la identificación única
de dicha persona". Una huella de voz usada para identificar a quien habla es un dato biométrico
(I-1801). -/
theorem biometrico_es_sensible : esSensible .biometrico = true := rfl

/-- El dato de que una persona es apátrida o refugiada es sensible. -/
example : esSensible .apatridaORefugiado = true := rfl

/-- Art. 25: "Se considerarán categorías especiales de datos personales, los siguientes: a) Datos
sensibles; b) Datos de niñas, niños y adolescentes; c) Datos de salud; y, d) Datos de personas
con discapacidad y de sus sustitutos, relativos a la discapacidad." -/
def esCategoriaEspecial (d : TipoDato) (titularMenorDeEdad : Bool) : Bool :=
  esSensible d || titularMenorDeEdad || d == .salud || d == .relativoADiscapacidad

/-- Todo dato sensible es de categoría especial, sea quien sea su titular. -/
theorem sensible_es_especial (d : TipoDato) (menor : Bool) (h : esSensible d = true) :
    esCategoriaEspecial d menor = true := by
  simp [esCategoriaEspecial, h]

/-- Cualquier dato de una niña, niño o adolescente es de categoría especial, aunque sea el más
común. -/
theorem dato_de_menor_es_especial (d : TipoDato) : esCategoriaEspecial d true = true := by
  simp [esCategoriaEspecial]

/-! ## Art. 2, último inciso: datos accesibles al público -/

/-- Quién es el titular del dato, en los términos del último inciso del Art. 2. -/
inductive Titular where
  | profesional
  /-- "comerciantes, representantes y socios y accionistas de personas jurídicas" -/
  | comercianteOSocio
  | servidorPublico
  /-- Cualquier otra persona natural. -/
  | particular
  deriving Repr, DecidableEq

/-- Los cuatro datos de contacto que el Art. 2 hace públicos: "nombres y apellidos, funciones o
puestos desempeñados, dirección postal o electrónica, y, número de teléfono profesional". -/
def esDatoDeContacto : TipoDato → Bool
  | .nombresYApellidos | .funcionOPuesto | .direccionPostalOElectronica
  | .telefonoProfesional => true
  | _ => false

/-- Art. 2: "Son accesibles al público y susceptibles de tratamiento los datos personales
referentes al contacto de profesionales y los datos de comerciantes, representantes y socios y
accionistas de personas jurídicas y servidores públicos, siempre y cuando se refieran al
ejercicio de su profesión, oficio, giro de negocio, competencias, facultades, atribuciones o
cargo". Y: "En el caso de los servidores públicos, además serán de acceso público y susceptibles
de tratamiento de datos, el histórico y vigente de la declaración patrimonial y de su
remuneración."

`enEjercicio` dice si el dato se refiere a la profesión, el negocio o el cargo. La declaración
patrimonial y la remuneración se refieren siempre al cargo (I-1802). -/
def accesibleAlPublico (t : Titular) (d : TipoDato) (enEjercicio : Bool) : Bool :=
  enEjercicio &&
    match t with
    | .particular => false
    | .servidorPublico =>
      esDatoDeContacto d || d == .declaracionPatrimonial || d == .remuneracion
    | _ => esDatoDeContacto d

/-- Fuera del ejercicio del cargo o del oficio, el Art. 2 no hace público ningún dato. -/
theorem fuera_del_ejercicio_nada_es_publico (t : Titular) (d : TipoDato) :
    accesibleAlPublico t d false = false := by
  simp [accesibleAlPublico]

/-- La remuneración y la declaración patrimonial son públicas solo para servidores públicos. -/
theorem remuneracion_solo_de_servidores (t : Titular) (e : Bool)
    (h : accesibleAlPublico t .remuneracion e = true) : t = .servidorPublico := by
  cases t <;> cases e <;> simp_all [accesibleAlPublico, esDatoDeContacto]

/-- Ningún dato que el Art. 2 hace accesible al público es sensible. Un servidor público en el
ejercicio de su cargo tiene públicos su nombre, cargo, contacto, declaración y remuneración, pero
no su voz o su rostro como dato biométrico, ni su salud, ni su filiación política: para esos
datos rige el Art. 26. -/
theorem publico_no_es_sensible (t : Titular) (d : TipoDato) (e : Bool)
    (h : accesibleAlPublico t d e = true) : esSensible d = false := by
  cases t <;> cases d <;> cases e <;> simp_all [accesibleAlPublico, esDatoDeContacto, esSensible]

/-- El caso concreto: la huella de voz de un servidor público, aun en el ejercicio de su cargo,
no es un dato accesible al público por el Art. 2. -/
theorem voz_de_servidor_no_es_publica :
    accesibleAlPublico .servidorPublico .biometrico true = false := rfl

/-- El nombre de un servidor público en el ejercicio de su cargo sí lo es. -/
example : accesibleAlPublico .servidorPublico .nombresYApellidos true = true := rfl

/-- La filiación política de un servidor público no es pública por el Art. 2: es un dato
sensible (Art. 4). Su tratamiento necesita una de las excepciones del Art. 26. -/
example : accesibleAlPublico .servidorPublico .filiacionPolitica true = false := rfl

end LeyesEcuador.LOPDP
