import LeyesEcuador.Basico

/-!
# La capacidad mercantil (Código de Comercio, Arts. 39 a 42 y 44 a 47)

Autor: Daniel Sánchez

Quién puede ser comerciante, qué hacen las niñas, niños y adolescentes emancipados o no, y qué
bienes responden por el cónyuge comerciante. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-- Art. 40: no pueden ejercer "Los servidores públicos a quienes las normas legales prohíban el
ejercicio de actividades empresariales o comerciales" ni "Los quebrados y los insolventes que no
hayan obtenido rehabilitación." -/
def inhabilitadoParaComerciar (servidorConProhibicion quebradoOInsolvente rehabilitado : Bool) :
    Bool :=
  servidorConProhibicion || (quebradoOInsolvente && !rehabilitado)

/-- Art. 39: "Toda persona capaz para contratar de acuerdo a las disposiciones del Código Civil,
puede ejercer la actividad mercantil o comercial."

Art. 41: quienes no tienen capacidad para contratar "tampoco la tienen para ejecutar actividades
comerciales o empresariales, salvo las modificaciones que establecen los artículos siguientes." -/
def puedeEjercerElComercio (capazParaContratar requisitosAdicionales inhabilitado : Bool) : Bool :=
  capazParaContratar && requisitosAdicionales && !inhabilitado

theorem quebrado_sin_rehabilitar_no_ejerce (c r s : Bool) :
    puedeEjercerElComercio c r (inhabilitadoParaComerciar s true false) = false := by
  simp [puedeEjercerElComercio, inhabilitadoParaComerciar]

theorem incapaz_no_ejerce (r i : Bool) : puedeEjercerElComercio false r i = false := by
  simp [puedeEjercerElComercio]

/-- Situación del menor respecto de la empresa. -/
inductive SituacionDelMenor where
  | emancipado (cumpleEdadParaTrabajar : Bool)
  | noEmancipadoOBajoGuarda
  deriving Repr, DecidableEq

/-- Quién ejerce la actividad. -/
inductive QuienEjerce where
  | elMismo
  | representanteOGuardador
  | nadie
  deriving Repr, DecidableEq

/-- Art. 42: los emancipados pueden ejercer en nombre propio; los no emancipados y los sometidos a
guarda pueden tener intereses en empresas, y "el ejercicio de la actividad empresarial en este caso
se desarrollará a través de su representante legal o guardador, según el caso." -/
def quienEjerceLaActividad : SituacionDelMenor → QuienEjerce
  | .emancipado true => .elMismo
  | .emancipado false => .nadie
  | .noEmancipadoOBajoGuarda => .representanteOGuardador

/-- Art. 45: el emancipado con la edad para trabajar ejerce el comercio "siempre que para ello
fuere autorizado por su tutor". La autorización se presume cuando "ejerce públicamente el comercio,
aunque no se hubiere otorgado escritura, mientras no haya reclamación o protesta de su tutor,
puesta de antemano en conocimiento del público o del que contratare" (I-4003). -/
def autorizadoParaComerciar (cumpleEdad autorizacionExpresa ejercePublicamente
    protestaDelTutor protestaConocidaDeAntemano : Bool) : Bool :=
  cumpleEdad && (autorizacionExpresa ||
    (ejercePublicamente && !(protestaDelTutor && protestaConocidaDeAntemano)))

example : autorizadoParaComerciar true false true false false = true := by decide
example : autorizadoParaComerciar true false true true true = false := by decide
example : autorizadoParaComerciar true false true true false = true := by decide
example : autorizadoParaComerciar false true true false false = false := by decide

/-- Art. 46: los menores emancipados autorizados "se reputarán como plenamente capaces en el uso que
hagan de esta autorización para ejercer el comercio". -/
def capazParaElActo (autorizado actoDeSuComercio : Bool) : Bool := autorizado && actoDeSuComercio

example : capazParaElActo true false = false := by decide

/-- Art. 47: quienes administran su peculio profesional y ejecutan algún acto de comercio
"quedarán obligados hasta el monto de su peculio y sometidos a las leyes de comercio." -/
def responsabilidadDelMenorConPeculio (deuda peculio : Centavos) : Centavos := min deuda peculio

theorem nunca_responde_mas_que_el_peculio (d p : Centavos) :
    responsabilidadDelMenorConPeculio d p ≤ p := by
  simp only [responsabilidadDelMenorConPeculio]
  exact Nat.min_le_right _ _

/-- Qué bienes responden de los actos mercantiles del cónyuge comerciante. -/
inductive BienesQueResponden where
  | laSociedadConyugal
  | soloBienesExclusivos
  /-- Actos del primer inciso del Art. 181 del Código Civil. -/
  | reglaDelCodigoCivil
  deriving Repr, DecidableEq

/-- Art. 44: sin disolución de la sociedad conyugal ni capitulaciones que excluyan los bienes del
negocio, "los actos mercantiles del cónyuge comerciante o empresario obligan a la sociedad
conyugal." Con ellas, "responderá el comerciante o empresario con sus bienes exclusivamente. La
fecha de eficacia del acto de disolución o capitulaciones será la que determine el alcance de esta
responsabilidad." Las fechas son números de día (I-4004). -/
def bienesQueResponden (actoDelArt181 : Bool) (eficaciaDeLaExclusion : Option Nat)
    (diaDelActo : Nat) : BienesQueResponden :=
  if actoDelArt181 then .reglaDelCodigoCivil
  else match eficaciaDeLaExclusion with
    | none => .laSociedadConyugal
    | some d => if d ≤ diaDelActo then .soloBienesExclusivos else .laSociedadConyugal

example : bienesQueResponden false (some 100) 99 = .laSociedadConyugal := by decide
example : bienesQueResponden false (some 100) 100 = .soloBienesExclusivos := by decide

end LeyesEcuador.CodigoComercio
