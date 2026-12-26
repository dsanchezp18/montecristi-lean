import LeyesEcuador.IdentidadCivil.IdentidadNacimiento

/-!
# Nombres (LOGIDC, Arts. 36, 78, 78.1, 79 y 79.2)

Autor: Daniel Sánchez

Cuántos nombres puede llevar una persona, quién puede cambiarlos y cuántas veces cabe cada
trámite de nombres y apellidos. Los apellidos están en `IdentidadApellidos.lean`.

Desde 2024 (R.O.-S. 517) el cambio de nombres no exige motivo ni tiene número de veces.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil

/-! ## Art. 36: nombres -/

/-- Los nombres de una persona, por clase. Un nombre compuesto cuenta como uno. -/
structure Nombres where
  simples : Nat
  compuestos : Nat
  deriving Repr, DecidableEq

def Nombres.total (n : Nombres) : Nat := n.simples + n.compuestos

/-- Art. 36, numeral 1: "No podrá asignarse más de dos nombres simples o uno compuesto". Se
exige al menos un nombre, y el compuesto no se suma a uno simple (I-3204). -/
def cantidadPermitida (n : Nombres) : Bool :=
  decide (1 ≤ n.total) &&
    ((decide (n.simples ≤ 2) && n.compuestos == 0) || (n.simples == 0 && n.compuestos == 1))

/-- Hay exactamente tres combinaciones posibles. -/
theorem cantidadPermitida_iff (n : Nombres) :
    cantidadPermitida n = true ↔ n = ⟨1, 0⟩ ∨ n = ⟨2, 0⟩ ∨ n = ⟨0, 1⟩ := by
  rcases n with ⟨s, c⟩
  simp only [cantidadPermitida, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Nombres.mk.injEq]
  simp only [Nombres.total]
  omega

/-- Los nombres propuestos al inscribir. Lo que juzga la autoridad entra como dato. -/
structure NombresPropuestos where
  cantidad : Nombres
  /-- Se tienen por nombres en el uso general ecuatoriano. -/
  usoGeneralEcuatoriano : Bool := true
  /-- Extravagantes, ridículos, denigrantes, o que expresan cosas o nociones. -/
  extravagantes : Bool := false
  /-- Consagrados tradicionalmente como nombres. -/
  usoTradicional : Bool := false
  deriving Repr

/-- Art. 36, numeral 1: "Tratándose de hijos de padre o madre extranjeros podrán escogerse
libremente estos dos nombres." Numeral 2: no se asignan "palabras extravagantes, ridículas o que
denigren la dignidad humana o que expresen cosas o nociones, a menos que su uso como nombres se
hubiere consagrado tradicionalmente." La libertad de los hijos de extranjeros quita el uso
general, no el tope de dos ni el numeral 2. El Art. 38 repite para los hijos de padres extranjeros que
"podrán escogerse libremente los nombres" y se lee con el mismo alcance (I-3229). -/
def nombresAdmisibles (padreOMadreExtranjeros : Bool) (p : NombresPropuestos) : Bool :=
  cantidadPermitida p.cantidad && (p.usoGeneralEcuatoriano || padreOMadreExtranjeros) &&
    (!p.extravagantes || p.usoTradicional)

/-- Ser hijo de una persona extranjera nunca quita opciones, y nunca permite tres nombres. -/
theorem hijo_de_extranjeros_tope_de_dos (p : NombresPropuestos) :
    (nombresAdmisibles false p = true → nombresAdmisibles true p = true) ∧
      (nombresAdmisibles true p = true → p.cantidad.total ≤ 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [nombresAdmisibles, Bool.and_eq_true, Bool.or_false, Bool.or_true] at h ⊢
    exact ⟨⟨h.1.1, trivial⟩, h.2⟩
  · simp only [nombresAdmisibles, Bool.and_eq_true] at h
    rcases (cantidadPermitida_iff _).mp h.1.1 with h | h | h <;> simp [h, Nombres.total]

/-- Art. 36, inciso final: los ecuatorianos nacidos en el exterior se inscriben ante el cónsul "con
el nombre y número de nombres que permita el país de residencia y que consten en la respectiva
partida o certificado de nacimiento." -/
def nombresAdmisiblesEnElExterior (total permitidosEnElPais : Nat) (constanEnLaPartida : Bool) :
    Bool :=
  decide (total ≤ permitidosEnElPais) && constanEnLaPartida

/-- Tres nombres simples caben ante el cónsul si el país los permite, y nunca en el Ecuador. -/
example : nombresAdmisiblesEnElExterior 3 3 true = true ∧ cantidadPermitida ⟨3, 0⟩ = false := by
  decide

/-! ## Art. 78: cambio de nombres -/

/-- Quién firma o autoriza el pedido de cambio de nombres. -/
structure PedidoDeCambio where
  loPideElTitular : Bool := true
  loPideElRepresentante : Bool := false
  autorizaElRepresentante : Bool := false
  autorizaElJuez : Bool := false
  deriving Repr

/-- Art. 78: la persona mayor de edad cambia sus nombres "sin más que su voluntad". Los
absolutamente incapaces, "a través de sus representantes legales". Los relativamente incapaces,
"previa autorización de su representante legal o con autorización judicial". La capacidad es la del
Código Civil, como manda el artículo. -/
def puedeCambiarNombres (c : Capacidad) (p : PedidoDeCambio) : Bool :=
  match c with
  | .capaz => p.loPideElTitular
  | .absolutamenteIncapaz => p.loPideElRepresentante
  | .relativamenteIncapaz => p.loPideElTitular && (p.autorizaElRepresentante || p.autorizaElJuez)

/-- Por la sola edad, el titular cambia sus nombres sin permiso de nadie si y solo si es mayor de
edad. -/
theorem solo_su_voluntad_iff_mayor (e : Nat) :
    puedeCambiarNombres (capacidad e false false) {} = true ↔ esMayorDeEdad e = true := by
  rw [← capaz_por_edad_iff]
  cases h : capacidad e false false <;> simp [puedeCambiarNombres]

example :
    puedeCambiarNombres (capacidad 16 false false) { autorizaElJuez := true } = true ∧
    puedeCambiarNombres (capacidad 16 false false) {} = false ∧
    puedeCambiarNombres (capacidad 11 false false) { autorizaElJuez := true } = false ∧
    puedeCambiarNombres (capacidad 40 false true) {} = false := by decide

/-- Lo que se puede hacer con los nombres (Art. 78), además de cambiarlos por otros. -/
inductive Operacion where
  | alterarElOrden
  | suprimirSimple
  | aumentarSimple
  | unir
  deriving Repr, DecidableEq

/-- Art. 78: "suprimir uno o más, cuando conste con más de uno, aumentar uno cuando conste con un solo
nombre o unirlos cuando sean dos". Cada paso suprime un nombre simple. -/
def aplicar (o : Operacion) (n : Nombres) : Option Nombres :=
  match o with
  | .alterarElOrden => some n
  | .suprimirSimple => if 1 < n.total ∧ 1 ≤ n.simples then some ⟨n.simples - 1, n.compuestos⟩ else none
  | .aumentarSimple => if n.total = 1 then some ⟨n.simples + 1, n.compuestos⟩ else none
  | .unir => if n = ⟨2, 0⟩ then some ⟨0, 1⟩ else none

/-- Art. 78: "se seguirán las mismas reglas de los nombres en la inscripción de nacimiento." Si la
persona no tiene un nombre compuesto, toda operación lleva de una cantidad permitida a otra. -/
theorem operaciones_conservan_el_tope (o : Operacion) (n m : Nombres)
    (hn : cantidadPermitida n = true) (ho : aplicar o n = some m) (hc : n.compuestos = 0) :
    cantidadPermitida m = true := by
  rcases (cantidadPermitida_iff n).mp hn with h | h | h <;> subst h <;> cases o <;>
    simp [aplicar, Nombres.total] at ho hc <;> subst ho <;> decide

/-- Con un nombre compuesto no siempre: quien tiene un solo nombre compuesto cumple la condición del Art. 78
para aumentar uno, pero el resultado pasa el tope del Art. 36 (con la lectura de I-3204). -/
theorem aumentar_a_un_compuesto_pasa_el_tope :
    aplicar .aumentarSimple ⟨0, 1⟩ = some ⟨1, 1⟩ ∧ cantidadPermitida ⟨1, 1⟩ = false := by decide

/-! ## Arts. 78.1 y 79.2: rectificación -/

/-- Trámites que cambian la forma en que una persona consta en sus documentos. -/
inductive Tramite where
  | cambioDeNombres
  | rectificacionDeNombres
  | cambioDeApellidos
  | rectificacionDeApellidos
  deriving Repr, DecidableEq

/-- Cuántas veces cabe cada trámite. Art. 78.1: los nombres se rectifican "uno por uno o en conjunto,
por una sola vez". Art. 79: los apellidos usados se toman "por una sola vez, previa la
comprobación de la posesión notoria". Art. 79.2: los apellidos se rectifican "uno por uno o en su
conjunto, por una sola vez". El Art. 78 no pone límite al cambio de nombres. Cada límite se
cuenta por separado (I-3208). -/
def vecesPermitidas : Tramite → Option Nat
  | .cambioDeNombres => none
  | .rectificacionDeNombres | .cambioDeApellidos | .rectificacionDeApellidos => some 1

def cabeOtraVez (t : Tramite) (vecesUsado : Nat) : Bool :=
  match vecesPermitidas t with
  | none => true
  | some k => decide (vecesUsado < k)

/-- El único trámite que se puede repetir es el cambio de nombres. -/
theorem solo_los_nombres_se_repiten (t : Tramite) :
    (∀ n, cabeOtraVez t n = true) ↔ t = .cambioDeNombres := by
  constructor
  · intro h
    have := h 1
    revert this
    cases t <;> decide
  · rintro rfl _
    rfl

/-- Arts. 78.1 y 79.2: cabe rectificar cuando la persona titular considera que hay "un error en la
escritura y siempre que no altere la estructura morfológica." Para los apellidos, "sin necesidad de
documento probatorio alguno." `vecesUsado` cuenta las del mismo trámite: los dos tienen igual
límite. -/
def puedeRectificar (creeQueHayError alteraLaMorfologia : Bool) (vecesUsado : Nat) : Bool :=
  creeQueHayError && !alteraLaMorfologia && cabeOtraVez .rectificacionDeNombres vecesUsado

example : puedeRectificar true false 0 = true ∧ puedeRectificar true false 1 = false ∧
    puedeRectificar true true 0 = false := by decide

end LeyesEcuador.IdentidadCivil
