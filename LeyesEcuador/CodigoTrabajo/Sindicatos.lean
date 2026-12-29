import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.CodigoTrabajo.Capacidad

/-!
# Asociaciones de trabajadores y comité de empresa (Código del Trabajo, Arts. 440, 443, 444, 447, 448, 449, 452 a 455, 459 y 464 a 466)

Autor: Daniel Sánchez

Quién puede afiliarse, cuántos fundadores hacen falta, cuándo queda reconocida
la personería por el silencio del Ministerio, la cuota mínima, la protección
contra el despido mientras se constituye la organización y su indemnización,
y los números del comité de empresa: la junta constituyente, quién puede
dirigirlo y cuándo se disuelve. La mayoría absoluta es la de
`Constitucion.mayoriaAbsoluta`; los días se cuentan sobre números de día.

Los Arts. 442, 445, 446 y 462 están en `AsociacionesYEmbargos.lean`.
Quedan sin regla que se pueda calcular los Arts. 441, 450, 451, 456 a 458,
460, 461 y 463: declaran derechos, fines, funciones y trámites. El Art. 464
y el 465 se formalizan juntos (disolución del comité).

Las lecturas que el texto no fija son I-201 a I-208 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 440: quién puede afiliarse -/

/-- Art. 440: "Todo trabajador mayor de catorce años puede pertenecer a una
asociación profesional o a un sindicato." Se lee "mayor de" como más de catorce
años cumplidos, es decir, desde los quince (I-201). -/
def puedeAfiliarseAlSindicato (edad : Nat) : Bool := 14 < edad

/-- Quien puede afiliarse puede además celebrar contratos de trabajo por sí
mismo (Art. 35): el texto no deja afiliado a quien no podría ser trabajador. -/
theorem afiliable_es_habil_para_contratar (edad : Nat) (capacidadCivil : Bool)
    (h : puedeAfiliarseAlSindicato edad = true)
    (h18 : edad < 18 ∨ capacidadCivil = true) :
    habilParaContratar edad capacidadCivil = true := by
  simp only [puedeAfiliarseAlSindicato, decide_eq_true_eq] at h
  rcases h18 with h18 | h18
  · exact quince_anios_habil edad capacidadCivil (by omega) h18
  · simp [habilParaContratar, h18]

/-! ## Art. 443: fundadores -/

/-- Quiénes constituyen la asociación. -/
inductive PartesFundadoras where
  | trabajadores
  | empleadores
  deriving Repr, DecidableEq

/-- Art. 443: los fundadores, "en número no menor de treinta al tratarse de
trabajadores, o de tres al tratarse de empleadores", deben remitir los
documentos. Art. 440: cuando el empleador tiene varias agencias o sucursales,
"los requisitos de número y los demás que exija la ley se establecerán en
relación con cada una de tales agencias o sucursales." -/
def fundadoresSuficientes (partes : PartesFundadoras) (fundadores : Nat) : Bool :=
  match partes with
  | .trabajadores => 30 ≤ fundadores
  | .empleadores => 3 ≤ fundadores

/-- Un sindicato de trabajadores con 29 fundadores no se puede constituir; uno de
empleadores con 3, sí. -/
example : fundadoresSuficientes .trabajadores 29 = false ∧
    fundadoresSuficientes .empleadores 3 = true := by decide

/-! ## Arts. 444 y 445: registro y personería -/

/-- Art. 444: "Recibida la documentación en el Ministerio de Trabajo y Empleo, el
Ministro, en el plazo máximo de treinta días, ordenará el registro". Y: "En
caso de que el Ministro no hubiere cumplido con lo dispuesto en el inciso
anterior, o en el artículo siguiente, quedará de hecho reconocida la
personería jurídica del sindicato o asociación profesional." Art. 445: la
negativa por estatutos contrarios a la ley se comunica "dentro del plazo
fijado en el artículo anterior". `diasHastaRespuesta` son los días que tardó el
Ministro en ordenar el registro o en comunicar la negativa motivada; `none` si
no lo hizo (I-202). -/
def personeriaReconocidaDeHecho (diasHastaRespuesta : Option Nat) : Bool :=
  match diasHastaRespuesta with
  | none => true
  | some dias => 30 < dias

/-- Con respuesta a los treinta días justos no hay reconocimiento de hecho; al
día treinta y uno, sí. -/
example : personeriaReconocidaDeHecho (some 30) = false ∧
    personeriaReconocidaDeHecho (some 31) = true ∧
    personeriaReconocidaDeHecho none = true := by decide

/-! ## Art. 447, numeral 7: cuota mínima -/

/-- Art. 447, numeral 7: los estatutos fijan "la cuota mínima que deberá pagar
cada trabajador, que no podrá ser inferior al uno por ciento de su
remuneración." La cuota mínima se redondea hacia arriba al centavo, para no
quedar bajo el uno por ciento (I-203). -/
def cuotaSindicalMinima (remuneracion : Centavos) : Centavos := (remuneracion + 99) / 100

/-- Una cuota es válida si no es inferior al uno por ciento. -/
def cuotaSindicalValida (cuota remuneracion : Centavos) : Bool := remuneracion ≤ cuota * 100

/-- La cuota mínima calculada es la menor cuota válida. -/
theorem cuotaSindicalValida_iff (c r : Nat) :
    cuotaSindicalValida c r = true ↔ cuotaSindicalMinima r ≤ c := by
  simp only [cuotaSindicalValida, cuotaSindicalMinima, decide_eq_true_eq]
  show (r ≤ c * 100) ↔ ((r + 99) / 100 ≤ c)
  omega

/-- Art. 447, numeral 7: "En las empresas donde exista la asociación
profesional o sindicato formado de acuerdo a la ley, aun los trabajadores no
sindicalizados estarán obligados a pagar esta cuota mínima." -/
def debePagarCuotaMinima (sindicalizado existeSindicatoEnLaEmpresa : Bool) : Bool :=
  sindicalizado || existeSindicatoEnLaEmpresa

/-- Donde hay sindicato, todos pagan, sean o no afiliados. -/
theorem donde_hay_sindicato_todos_pagan (s : Bool) :
    debePagarCuotaMinima s true = true := by
  simp [debePagarCuotaMinima]

/-- Con un sueldo de US$ 450 la cuota mínima es de US$ 4,50. -/
example : cuotaSindicalMinima (usd 450) = 450 := by decide

/-! ## Arts. 452 a 455: protección contra el despido -/

/-- Art. 452: "el empleador no podrá despedir a ninguno de sus trabajadores,
desde el momento en que éstos notifiquen al respectivo inspector del trabajo
que se han reunido en asamblea general para constituir un sindicato o comité de
empresa, o cualquier otra asociación de trabajadores, hasta que se integre la
primera directiva." Art. 453: el proceso de aprobar estatutos y designar la
primera directiva "no podrá durar más de treinta días contados desde la fecha
en que se hubiere verificado la notificación al inspector de trabajo, salvo el
caso de que el Ministerio de Trabajo y Empleo no hubiere procedido al registro
de los estatutos dentro de este plazo. Si esto sucediere, el tiempo de
protección se extenderá hasta cinco días después de aquel en que se aprueben
los estatutos."

Último día de protección, contado desde el día de la notificación: el de la
integración de la primera directiva, con tope de treinta días; si el
Ministerio no registró dentro de los treinta días, cinco días después de la
aprobación de los estatutos (I-204). Con `none`, los estatutos todavía no se
aprueban y el resultado es provisional: vale solo dentro de los treinta días. -/
def ultimoDiaDeProteccion (notificacion primeraDirectiva : Nat)
    (aprobacionDeEstatutos : Option Nat) : Nat :=
  match aprobacionDeEstatutos with
  | some aprobacion =>
      if notificacion + 30 < aprobacion then aprobacion + 5
      else min primeraDirectiva (notificacion + 30)
  | none => min primeraDirectiva (notificacion + 30)

/-- Está protegido el trabajador el día `dia` si ya se notificó al inspector y
no pasó el último día de protección. Pasados los treinta días sin registro, la
protección sigue mientras la aprobación esté pendiente. -/
def protegidoContraElDespido (notificacion primeraDirectiva : Nat)
    (aprobacionDeEstatutos : Option Nat) (dia : Nat) : Bool :=
  decide (notificacion ≤ dia) &&
    (decide (dia ≤ ultimoDiaDeProteccion notificacion primeraDirectiva aprobacionDeEstatutos)
      || (aprobacionDeEstatutos.isNone && decide (notificacion + 30 < dia)))

/-- El día 40, sin registro todavía, el trabajador sigue protegido. -/
example : protegidoContraElDespido 0 100 none 40 = true := by decide

/-- Si el Ministerio registra los estatutos dentro de los treinta días, la
protección nunca pasa de treinta días desde la notificación. -/
theorem proteccion_tope_de_treinta_dias (n p a : Nat) (h : a ≤ n + 30) :
    ultimoDiaDeProteccion n p (some a) ≤ n + 30 := by
  simp only [ultimoDiaDeProteccion]
  split <;> omega

/-- Si el Ministerio no registró dentro de los treinta días, la protección dura
hasta cinco días después de aprobados los estatutos y pasa de los treinta días. -/
theorem proteccion_se_extiende (n p a : Nat) (h : n + 30 < a) :
    ultimoDiaDeProteccion n p (some a) = a + 5 ∧ n + 30 < ultimoDiaDeProteccion n p (some a) := by
  simp only [ultimoDiaDeProteccion]
  split <;> omega

/-- Antes de la notificación al inspector no hay protección (la notificación al
empleador no cuenta: Art. 454, "sólo con fines informativos"). -/
theorem sin_notificacion_sin_proteccion (n p : Nat) (a : Option Nat) (dia : Nat) (h : dia < n) :
    protegidoContraElDespido n p a dia = false := by
  simp only [protegidoContraElDespido, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Art. 454: el inspector del trabajo notificará al empleador "dentro de
veinticuatro horas de haberla recibido". Horas que tardó. -/
def notificacionAlEmpleadorEnPlazo (horas : Nat) : Bool := horas ≤ 24

/-- Art. 452: el empleador no puede despedir salvo "los casos del artículo
172". Hay despido prohibido si el trabajador estaba protegido y no medió una
causa del Art. 172. -/
def despidoProhibidoPorOrganizacion (protegido causaDelArt172 : Bool) : Bool :=
  protegido && !causaDelArt172

/-- Art. 455: el empleador que contraviniere la prohibición "indemnizará al
trabajador despedido con una suma equivalente al sueldo o salario de un año."
Doce remuneraciones mensuales (I-205). -/
def indemnizacionPorDespidoEnOrganizacion (protegido causaDelArt172 : Bool)
    (remuneracionMensual : Centavos) : Centavos :=
  if despidoProhibidoPorOrganizacion protegido causaDelArt172 then 12 * remuneracionMensual else 0

/-- La indemnización es de doce remuneraciones cuando el despido está prohibido
y cero en otro caso. -/
theorem indemnizacion_doce_o_cero (p c : Bool) (r : Nat) :
    indemnizacionPorDespidoEnOrganizacion p c r = 12 * r ∨
    indemnizacionPorDespidoEnOrganizacion p c r = 0 := by
  unfold indemnizacionPorDespidoEnOrganizacion
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Quien despide por una causa del Art. 172 no paga esta indemnización. -/
theorem causa_172_sin_indemnizacion (p : Bool) (r : Centavos) :
    indemnizacionPorDespidoEnOrganizacion p true r = 0 := by
  simp [indemnizacionPorDespidoEnOrganizacion, despidoProhibidoPorOrganizacion]

/-! ## Arts. 452 y 459: junta constituyente del comité de empresa -/

/-- Art. 452: "Para organizar un comité de empresa, la asamblea deberá estar
constituida por más del cincuenta por ciento de los trabajadores, pero en
ningún caso podrá constituirse con un número inferior a treinta trabajadores."
Se exigen las dos cosas (I-206). Art. 459, numeral 1: el comité se considera
constituido si "participen en la junta constituyente el número de trabajadores
señalado en el artículo 452 de este Código". -/
def juntaConstituyenteValida (asistentes trabajadoresDeLaEmpresa : Nat) : Bool :=
  mayoriaAbsoluta asistentes trabajadoresDeLaEmpresa && 30 ≤ asistentes

/-- Art. 459: "En toda empresa que cuente con treinta trabajadores o más, podrá
organizarse un comité de empresa". -/
def puedeOrganizarseComite (trabajadoresDeLaEmpresa : Nat) : Bool := 30 ≤ trabajadoresDeLaEmpresa

/-- Si la junta es válida y los asistentes son trabajadores de la empresa, la
empresa tiene treinta o más: los dos artículos concuerdan. -/
theorem junta_valida_implica_empresa_de_treinta (a t : Nat) (h : a ≤ t)
    (hj : juntaConstituyenteValida a t = true) : puedeOrganizarseComite t = true := by
  simp only [juntaConstituyenteValida, puedeOrganizarseComite, Bool.and_eq_true,
    decide_eq_true_eq] at hj ⊢
  omega

/-- En una empresa de treinta trabajadores hacen falta los treinta. -/
theorem empresa_de_treinta_exige_todos (a : Nat) (h : a ≤ 30) :
    juntaConstituyenteValida a 30 = true ↔ a = 30 := by
  simp only [juntaConstituyenteValida, mayoriaAbsoluta, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- En una empresa de cien trabajadores bastan cincuenta y uno. -/
example : juntaConstituyenteValida 51 100 = true ∧ juntaConstituyenteValida 50 100 = false := by
  decide

/-- Art. 459, numeral 4: "Los miembros de la directiva han de ser afiliados a la
asociación de su correspondiente rama de trabajo, ecuatorianos y mayores de
edad". La mayoría de edad se cuenta desde los dieciocho años (I-207). -/
def puedeIntegrarLaDirectivaDelComite (afiliadoALaRama ecuatoriano : Bool) (edad : Nat) : Bool :=
  afiliadoALaRama && ecuatoriano && 18 ≤ edad

/-! ## Arts. 464 y 465: disolución del comité -/

/-- Art. 464: no es causa de disolución que el número de miembros llegue "a ser
inferior al fijado en el primer inciso del artículo 459". Art. 465: tampoco que
los miembros queden "reducidos a menos del cincuenta por ciento del total de
trabajadores de la empresa", "salvo que su número llegue a ser inferior al
veinticinco por ciento del total." El comité se disuelve solo si sus miembros
son menos del veinticinco por ciento de los trabajadores (I-208). -/
def comiteDisuelto (miembros trabajadoresDeLaEmpresa : Nat) : Bool :=
  !alMenos 1 4 miembros trabajadoresDeLaEmpresa

/-- El comité se disuelve exactamente cuando `miembros * 4 < trabajadores`. -/
theorem comiteDisuelto_iff (m t : Nat) :
    comiteDisuelto m t = true ↔ m * 4 < t := by
  simp only [comiteDisuelto, alMenos, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Art. 464: bajar de treinta miembros no disuelve el comité mientras sigan
siendo al menos el veinticinco por ciento. -/
theorem menos_de_treinta_no_disuelve (m t : Nat) (h : t ≤ m * 4) :
    comiteDisuelto m t = false := by
  have := comiteDisuelto_iff m t
  cases hc : comiteDisuelto m t
  · rfl
  · rw [hc] at this; simp at this; omega

/-- Art. 465: bajar de la mitad tampoco, mientras no se baje del veinticinco por
ciento. -/
theorem menos_de_la_mitad_no_disuelve (m t : Nat) (h : t ≤ m * 4) (_h2 : m * 2 < t) :
    comiteDisuelto m t = false := menos_de_treinta_no_disuelve m t h

/-- Con veintinueve miembros sobre cien trabajadores el comité subsiste; con
veinticuatro, se disuelve. -/
example : comiteDisuelto 29 100 = false ∧ comiteDisuelto 24 100 = true := by decide

/-! ## Arts. 448, 449 y 466: afiliación, directivas y permanencia del comité -/

/-- Art. 448: "Para pertenecer a cualquier asociación legalmente constituida es indispensable que conste por escrito la declaración expresa de que se quiere integrar a tal asociación." Un sistema que presume la voluntad no vale. -/
def afiliacionValida (declaracionExpresaEscrita : Bool) : Bool := declaracionExpresaEscrita

/-- Art. 449: las directivas "deberán estar integradas únicamente por trabajadores propios de la empresa a la cual pertenezcan". La lista dice, por cada directivo, si es trabajador de la empresa. -/
def directivaValida (esTrabajadorDeLaEmpresa : List Bool) : Bool :=
  esTrabajadorDeLaEmpresa.all id

/-- Art. 449: basta un directivo de fuera para que la directiva no valga. -/
theorem directivo_externo_invalida (l : List Bool) : directivaValida (false :: l) = false := by
  simp [directivaValida]

/-- Art. 466: "Los actos o contratos del empleador que fraccionen la empresa o negocio no acarrearán la desaparición del comité, aunque a consecuencia del acto o contrato los trabajadores tengan que dividirse en grupos cuyo número sea inferior a treinta." -/
def comiteDesapareceTrasFraccionamiento (_trabajadoresPorGrupo : List Nat) : Bool := false

/-- Art. 466: ni con grupos de menos de treinta desaparece el comité. -/
example : comiteDesapareceTrasFraccionamiento [10, 12] = false := rfl

end LeyesEcuador.CodigoTrabajo
