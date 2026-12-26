import LeyesEcuador.IdentidadCivil.IdentidadNombres

/-!
# Apellidos (LOGIDC, Arts. 37, 38, 47, 79 y 79.1)

Autor: Daniel Sánchez

En qué orden van los apellidos al inscribir o adoptar, y cómo se cambian después.

El inciso segundo del Art. 37 fue declarado inconstitucional en la sentencia
6-17-IN/25 (R.O. E.C. 176, 9-III-2026) porque impide cambiar el orden de los apellidos
de niñas, niños y adolescentes después de la inscripción. La Corte difirió el efecto
hasta que la Asamblea legisle, así que el texto todavía rige. Antes, la sentencia
42-21-CN/22 ya había abierto el cambio por vía judicial cuando el orden afecta la
integridad psíquica de la niña o el niño, con efecto en casos análogos.

La nota de Lexis explica por qué una frase del Art. 37 va entre comillas: la agregó la
sentencia 008-17-SCN-CC.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil

/-! ## Arts. 37 y 38: apellidos -/

/-- Los apellidos de una persona; el segundo puede faltar. -/
structure Apellidos where
  primero : String
  segundo : Option String := none
  deriving Repr, DecidableEq

inductive Orden where
  | paternoPrimero
  | maternoPrimero
  deriving Repr, DecidableEq

/-- Art. 37: "El orden de los apellidos que la pareja haya escogido para el primer hijo regirá para
el resto de la descendencia de este vínculo." Para el primer hijo vale el acuerdo y, si no lo
hay, "precederá el apellido paterno al materno". Sirve para una madre y un padre: si las
filiaciones son dos maternas o dos paternas (184-18-SEP-CC), el texto no dice qué hacer sin
acuerdo (I-3206).

Art. 38: en las inscripciones de hijos de padres extranjeros, "los apellidos se asignarán en el orden
y en el género facultados por la legislación vigente del país del padre o de la madre del inscrito o
inscrita". `ordenPorLeyExtranjera` es ese orden; si lo hay, va antes que las reglas del Art. 37
(I-3228). -/
def ordenDeApellidos (ordenDelPrimerHijo acuerdo : Option Orden)
    (ordenPorLeyExtranjera : Option Orden := none) : Orden :=
  match ordenPorLeyExtranjera, ordenDelPrimerHijo, acuerdo with
  | some o, _, _ => o
  | none, some o, _ => o
  | none, none, some o => o
  | none, none, none => .paternoPrimero

/-- Sin acuerdo va primero el apellido paterno, salvo que la ley del país de los padres extranjeros
ponga primero el materno. -/
example : ordenDeApellidos none none = .paternoPrimero ∧
    ordenDeApellidos none none (some .maternoPrimero) = .maternoPrimero := by decide

/-- Bajo el Art. 37, un acuerdo posterior de la pareja no cambia el orden ya usado: todos los hijos del
mismo vínculo llevan el del primero. -/
theorem hermanos_mismo_orden (acuerdo1 acuerdo2 acuerdo3 : Option Orden) :
    ordenDeApellidos (some (ordenDeApellidos none acuerdo1)) acuerdo2 =
      ordenDeApellidos (some (ordenDeApellidos none acuerdo1)) acuerdo3 := rfl

/-- Art. 37: "Los apellidos serán el primero de cada uno de los padres." -/
def apellidosConDosFiliaciones (padre madre : Apellidos) : Orden → Apellidos
  | .paternoPrimero => ⟨padre.primero, some madre.primero⟩
  | .maternoPrimero => ⟨madre.primero, some padre.primero⟩

/-- Art. 37: "Si existe una sola filiación, se asignarán los mismos apellidos del progenitor que
realice la inscripción." Y: "En caso de tener el progenitor o progenitora un solo apellido, se
le asignará al inscrito dos veces el mismo apellido." -/
def apellidosConUnaFiliacion (p : Apellidos) : Apellidos :=
  ⟨p.primero, some (p.segundo.getD p.primero)⟩

/-- Con una sola filiación, el hijo de quien tiene dos apellidos queda con los mismos dos, en el mismo
orden. -/
theorem una_filiacion_repite_apellidos (a b : String) :
    apellidosConUnaFiliacion ⟨a, some b⟩ = ⟨a, some b⟩ := rfl

/-- Si en dos generaciones no hay acuerdo, el nieto lleva los apellidos paternos de sus dos
abuelos varones. Los de las dos abuelas no llegan a la tercera generación. -/
theorem sin_acuerdo_se_pierden_las_abuelas (abuelo1 abuela1 abuelo2 abuela2 : Apellidos) :
    let sinAcuerdo := ordenDeApellidos none none
    apellidosConDosFiliaciones (apellidosConDosFiliaciones abuelo1 abuela1 sinAcuerdo)
        (apellidosConDosFiliaciones abuelo2 abuela2 sinAcuerdo) sinAcuerdo =
      ⟨abuelo1.primero, some abuelo2.primero⟩ := rfl

/-- Cambio judicial del orden de los apellidos de una persona menor de edad, según la sentencia
42-21-CN/22: hay afectación a la integridad psíquica, el juez la escuchó, dispuso evaluaciones
técnicas y escuchó a sus progenitores o representantes. El acuerdo de los progenitores se
valora, pero no es condición. -/
structure CambioJudicialDeOrden where
  afectaLaIntegridadPsiquica : Bool
  escuchoALaPersona : Bool
  huboEvaluacionesTecnicas : Bool
  escuchoALosProgenitores : Bool
  deriving Repr

/-- Art. 37 como se aplica mientras la Asamblea no cumpla la sentencia 6-17-IN/25: el cambio de orden
que abrió la sentencia 42-21-CN/22 lo decide un juez y es para personas menores de edad. `edad` es la
que tenía la persona cuando se presentó el pedido: a quien cumplió dieciocho durante el proceso
también le alcanza (I-3207). Esta función cubre solo esa vía. La de la posesión notoria del Art. 79
sigue abierta y está en `viaDeLosApellidos`. -/
def puedeCambiarseElOrden (edad : Nat) (c : CambioJudicialDeOrden) : Bool :=
  esMenorDeEdad edad && c.afectaLaIntegridadPsiquica && c.escuchoALaPersona &&
    c.huboEvaluacionesTecnicas && c.escuchoALosProgenitores

/-- La vía de la sentencia 42-21-CN/22 no sirve a quien ya tenía dieciocho años al presentar el pedido.
Le queda la posesión notoria del Art. 79. -/
theorem la_via_de_42_21_no_cambia_el_orden_de_mayores (e : Nat) (c : CambioJudicialDeOrden)
    (h : esMayorDeEdad e = true) : puedeCambiarseElOrden e c = false := by
  simp [puedeCambiarseElOrden, esMenorDeEdad, h]

/-! ## Art. 47: apellidos del hijo adoptivo -/

/-- Art. 47: llevan el primer apellido de cada adoptante "en el orden que hayan convenido de común
acuerdo; en el caso de que no exista acuerdo, precederá el apellido paterno al materno." Si hubo
"descendencia previa conjunta, los apellidos del hijo o hija adoptada guardarán el orden de los
apellidos determinados a esa descendencia previa." -/
def ordenDelAdoptado (descendenciaPrevia acuerdo : Option Orden) : Orden :=
  descendenciaPrevia.getD (acuerdo.getD .paternoPrimero)

/-- La regla de la adopción es la misma del Art. 37. -/
theorem adoptado_igual_que_hijo (d a : Option Orden) :
    ordenDelAdoptado d a = ordenDeApellidos d a := by
  cases d <;> cases a <;> rfl

/-! ## Arts. 79 y 79.1: apellidos por posesión notoria -/

/-- Uso de un apellido distinto del inscrito. -/
structure PosesionNotoria where
  edad : Nat
  /-- Incapacidad absoluta que no viene de la edad. -/
  incapacidadAbsoluta : Bool := false
  /-- Años completos de uso consecutivo e ininterrumpido. -/
  aniosDeUso : Nat
  usoDuranteTodaLaVida : Bool := false
  loPideElRepresentante : Bool := false
  mediosDePrueba : Nat := 2
  vecesUsado : Nat := 0
  deriving Repr

/-- Art. 79: la persona mayor de edad necesita uso "por al menos dos años consecutivos"; la menor de
edad, que "la utilización del o los apellidos sea durante toda su vida y por petición y
autorización del representante legal"; y las demás personas absolutamente incapaces, salvo los
impúberes, "por al menos cinco años consecutivos". Un adolescente con incapacidad absoluta sigue
esta última regla (I-3209). -/
def usoSuficiente (p : PosesionNotoria) : Bool :=
  if p.incapacidadAbsoluta && !esImpuber p.edad then
    decide (5 ≤ p.aniosDeUso) && p.loPideElRepresentante
  else if esMenorDeEdad p.edad then p.usoDuranteTodaLaVida && p.loPideElRepresentante
  else decide (2 ≤ p.aniosDeUso)

/-- Art. 79.1: a la solicitud "se adjuntarán al menos dos medios probatorios". Art. 79: si no se
cumplen las condiciones, "el trámite será ventilado en sede judicial bajo procedimiento
sumario." -/
def viaDeLosApellidos (p : PosesionNotoria) : Via :=
  if usoSuficiente p && decide (2 ≤ p.mediosDePrueba) && cabeOtraVez .cambioDeApellidos p.vecesUsado
  then .administrativa
  else .judicial

/-- El mismo uso, de siete años, no basta a los diecisiete (no es de toda la vida) y sobra a los
dieciocho. -/
theorem cumplir_dieciocho_abre_la_via :
    viaDeLosApellidos { edad := 17, aniosDeUso := 7, loPideElRepresentante := true } = .judicial ∧
    viaDeLosApellidos { edad := 18, aniosDeUso := 7 } = .administrativa := by decide

/-- La regla es más dura con la persona adulta absolutamente incapaz: todo uso que le sirve le
serviría también si fuera capaz, y con dos a cuatro años solo alcanza la capaz. -/
theorem cinco_anios_mas_estricto (p : PosesionNotoria) (hm : esMayorDeEdad p.edad = true)
    (h : usoSuficiente { p with incapacidadAbsoluta := true } = true) :
    usoSuficiente { p with incapacidadAbsoluta := false } = true := by
  have he : esImpuber p.edad = false := by
    simp only [esMayorDeEdad, esImpuber, decide_eq_true_eq, decide_eq_false_iff_not] at hm ⊢
    omega
  simp only [usoSuficiente, he, Bool.not_false, Bool.and_self, ite_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [usoSuficiente, esMenorDeEdad, hm, Bool.false_and, Bool.not_true, Bool.false_eq_true,
    ite_false, decide_eq_true_eq]
  omega

example : viaDeLosApellidos { edad := 30, aniosDeUso := 2 } = .administrativa ∧
    viaDeLosApellidos { edad := 30, aniosDeUso := 1 } = .judicial ∧
    viaDeLosApellidos { edad := 30, aniosDeUso := 2, mediosDePrueba := 1 } = .judicial ∧
    viaDeLosApellidos { edad := 30, aniosDeUso := 9, vecesUsado := 1 } = .judicial := by decide

/-! ## Apellidos de los hijos de una víctima de femicidio (COIP, Art. 570) -/

/-- Hija o hijo de una víctima de femicidio que lleva el apellido de la persona condenada. -/
structure HuerfanoDeFemicidio where
  edad : Nat
  quiereCambiarlo : Bool
  /-- El cambio sería manifiestamente perjudicial para su desarrollo integral. -/
  manifiestamentePerjudicial : Bool := false
  /-- Lo que decide el juez cuando la opinión no lo obliga. -/
  elJuezLoEstima : Bool := false
  deriving Repr, DecidableEq

/-- COIP, Art. 570, numeral 5 (agregado en el R.O.-3S. 588, 27-VI-2024): antes de la sentencia por
femicidio el juez consulta a los huérfanos si quieren dejar el apellido de la persona condenada. La
opinión de los adolescentes lo obliga, salvo que sea manifiestamente perjudicial; la de los niños se
valora (I-3226). Esta ley no menciona el supuesto. -/
def cambiaElApellidoPorFemicidio (h : HuerfanoDeFemicidio) : Bool :=
  if esAdolescente h.edad && !h.manifiestamentePerjudicial then h.quiereCambiarlo
  else esMenorDeEdad h.edad && h.elJuezLoEstima

/-- El COIP abre lo que el Art. 79 cierra: a los catorce años, y sin haber usado nunca otro apellido, la
voluntad basta en ese juicio y no en el Registro Civil. -/
theorem femicidio_no_exige_posesion_notoria :
    cambiaElApellidoPorFemicidio { edad := 14, quiereCambiarlo := true } = true ∧
      usoSuficiente { edad := 14, aniosDeUso := 0, loPideElRepresentante := true } = false := by
  decide

end LeyesEcuador.IdentidadCivil
