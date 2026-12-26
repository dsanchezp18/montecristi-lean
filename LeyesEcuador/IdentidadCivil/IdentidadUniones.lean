import LeyesEcuador.IdentidadCivil.IdentidadNacimiento
import LeyesEcuador.CodigoCivil.CivilUniones
import LeyesEcuador.CodigoCivil.UnionDeHecho

/-!
# Matrimonio y unión de hecho (LOGIDC, Arts. 52, 55, 56, 59, 60, 61, 62, 63 y 103)

Autor: Daniel Sánchez

Qué debe verificar quien celebra un matrimonio, desde cuándo la unión de hecho cambia el
estado civil, a qué estado se vuelve cuando termina y en qué plazo se notifica.

El Art. 52 hablaba de un hombre y una mujer; la sentencia 10-18-CN/19 (R.O.-S. 96, 8-VII-2019)
lo cambió por dos personas, y la 11-18-CN/19 llegó a lo mismo para el Art. 67 de la
Constitución. La reforma de 2024 quitó del Art. 54 la prohibición de registrar matrimonios
de parejas del mismo sexo celebrados afuera.

Los requisitos de fondo están en `CodigoCivil/`: aquí se enlazan, no se repiten.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil CodigoCivil.Uniones

/-! ## Arts. 52, 55 y 103: celebración del matrimonio -/

/-- Lo que hace la autoridad antes de casar. -/
structure ActoMatrimonial where
  a : Contrayente
  b : Contrayente
  impedimentos : Impedimentos := {}
  verificoElRegistro : Bool := true
  dejoConstancia : Bool := true

/-- Art. 52: la autoridad "deberá verificar el registro personal único de los contrayentes y que estos
estén legalmente habilitados para contraer matrimonio civil, de lo cual se dejará constancia en el
acta respectiva." -/
def cumplioLaVerificacion (m : ActoMatrimonial) : Bool :=
  m.verificoElRegistro && m.dejoConstancia

/-- Art. 52: "El matrimonio es la unión entre dos personas". Los contrayentes están habilitados si
consienten y no hay impedimento del Art. 95 del Código Civil. -/
def estanHabilitados (m : ActoMatrimonial) : Bool :=
  consientenLibremente m.a m.b && causalesArt95 m.a m.b m.impedimentos == []

/-- Dos personas habilitadas cumplen el Art. 67 de la Constitución con la lectura de I-254, sean o no
del mismo sexo. -/
theorem habilitados_cumplen_art67 (m : ActoMatrimonial) (mismoSexo : Bool)
    (h : estanHabilitados m = true) :
    Constitucion.matrimonioArt67
      ⟨mismoSexo, !m.a.vicioDelConsentimiento, !m.b.vicioDelConsentimiento⟩ = true := by
  rw [← consentimiento_conforme_art67]
  simp only [estanHabilitados, Bool.and_eq_true] at h
  exact h.1

/-- Nadie menor de dieciocho años está habilitado. -/
theorem habilitados_son_mayores (m : ActoMatrimonial) (h : estanHabilitados m = true) :
    esMayorDeEdad m.a.edad = true ∧ esMayorDeEdad m.b.edad = true := by
  simp only [estanHabilitados, Bool.and_eq_true, beq_iff_eq] at h
  rw [← edad_para_casarse_es_mayoria, ← edad_para_casarse_es_mayoria]
  constructor
  · cases hc : puedeCasarsePorEdad m.a.edad
    · have := menor_de_edad_nulo m.a m.b m.impedimentos (Or.inl hc)
      rw [h.2] at this
      cases this
    · rfl
  · cases hc : puedeCasarsePorEdad m.b.edad
    · have := menor_de_edad_nulo m.a m.b m.impedimentos (Or.inr hc)
      rw [h.2] at this
      cases this
    · rfl

/-- Art. 103: el funcionario que "omita requisitos legales o reglamentarios exigidos para el efecto,
estará sujeto a las sanción de destitución del cargo". Omitir la verificación del Art. 52 es una de
esas omisiones; `omiteOtroRequisito` recoge las demás. -/
def arriesgaDestitucion (m : ActoMatrimonial) (omiteOtroRequisito : Bool) : Bool :=
  !cumplioLaVerificacion m || omiteOtroRequisito

/-- El funcionario responde aunque los contrayentes hayan estado habilitados: la sanción castiga la
omisión, no el resultado. -/
example : estanHabilitados { a := ⟨30, false⟩, b := ⟨28, false⟩, verificoElRegistro := false }
      = true ∧
    arriesgaDestitucion
      { a := ⟨30, false⟩, b := ⟨28, false⟩, verificoElRegistro := false } false = true := by
  decide

/-- Art. 55: en peligro de muerte inminente, los contrayentes "pueden solicitar por sí mismos o a través
de sus parientes hasta el cuarto grado de consanguinidad y segundo de afinidad la celebración del
matrimonio." -/
def puedePedirMatrimonioInExtremis (esContrayente : Bool) (v : LOSEP.Vinculo) : Bool :=
  esContrayente || LOSEP.parienteHasta 4 2 v

example : puedePedirMatrimonioInExtremis false (.consanguinidad 4) = true ∧
    puedePedirMatrimonioInExtremis false (.consanguinidad 5) = false := by decide

/-! ## Arts. 56, 61 y 62: estado civil -/

inductive EstadoCivil where
  | soltero
  | casado
  | divorciado
  | viudo
  | enUnionDeHecho
  deriving Repr, DecidableEq

/-- Art. 56: "La unión de hecho no actualizará el estado civil mientras la misma no se registre en la
Dirección General de Registro Civil, Identificación y Cedulación". -/
def estadoConUnion (anterior : EstadoCivil) (registrada : Bool) : EstadoCivil :=
  if registrada then .enUnionDeHecho else anterior

/-- Ni formar una unión de hecho ni divorciarse cambia el estado civil hasta que conste en el Registro
Civil (Código Civil, Art. 128, para el divorcio). -/
theorem sin_registro_no_hay_cambio (e : EstadoCivil) :
    estadoConUnion e false = e ∧ terminaElMatrimonio (.divorcio false) = false := ⟨rfl, rfl⟩

/-- Art. 61: "La unión de hecho termina por una de las formas determinadas en la ley."

Art. 62: la terminación "dará lugar a que las personas vuelvan a su estado civil anterior, a
excepción de cuando esta termine por muerte de uno de los convivientes, en cuyo caso se asimilará
como estado de viudez."

Estado de quien estaba en la unión registrada y no fue quien se casó con otra persona: esa persona
pasa a casada por su matrimonio. Si los convivientes se casan entre sí, los dos quedan casados: el
Art. 227 del Código Civil dice que su sociedad de bienes sigue como sociedad conyugal. -/
def estadoTrasLaUnion (anterior : EstadoCivil) (t : TerminoDeLaUnion) : EstadoCivil :=
  match t with
  | .matrimonio false => .casado
  | .muerte => .viudo
  | _ => if terminaLaUnion t then anterior else .enUnionDeHecho

/-- Solo hay cuatro resultados: sigue en unión, viudez, matrimonio entre los dos o el estado anterior. No
existe un estado propio de quien se separó, como sí lo hay para quien se divorcia. -/
theorem estados_posibles (e : EstadoCivil) (t : TerminoDeLaUnion) :
    estadoTrasLaUnion e t = .enUnionDeHecho ∨ estadoTrasLaUnion e t = .viudo ∨
      estadoTrasLaUnion e t = .casado ∨ estadoTrasLaUnion e t = e := by
  cases t with
  | muerte => exact Or.inr (Or.inl rfl)
  | mutuoConsentimiento b | voluntadDeUno b =>
    cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
  | matrimonio b =>
    cases b
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Quien era divorciado vuelve a serlo; quien era soltero, también. -/
example : estadoTrasLaUnion .divorciado (.mutuoConsentimiento true) = .divorciado ∧
    estadoTrasLaUnion .soltero (.voluntadDeUno true) = .soltero ∧
    estadoTrasLaUnion .soltero .muerte = .viudo ∧
    estadoTrasLaUnion .soltero (.voluntadDeUno false) = .enUnionDeHecho := by decide

/-- Si se casan entre sí quedan casados; si la otra persona se casa con un tercero, se vuelve al estado
anterior. -/
example : estadoTrasLaUnion .soltero (.matrimonio false) = .casado ∧
    estadoTrasLaUnion .soltero (.matrimonio true) = .soltero := by decide

/-! ## Art. 60: uniones que no se inscriben -/

/-- Art. 60: "No podrán registrarse uniones de hecho de menores de dieciocho años." Tampoco "las uniones
de hecho efectuadas en contravención a la ley." -/
def unionInscribible (edadA edadB : Nat) (contravieneLaLey : Bool) : Bool :=
  esMayorDeEdad edadA && esMayorDeEdad edadB && !contravieneLaLey

/-- La prohibición por edad no quita nada a una unión que cumple el Art. 222 del Código Civil, que ya
exige personas mayores de edad. -/
theorem union_del_codigo_civil_es_inscribible (a b : Conviviente) (hogar : Bool)
    (h : requisitosArt222 a b hogar = true) : unionInscribible a.edad b.edad false = true := by
  simp only [requisitosArt222, Bool.and_eq_true] at h
  simp [unionInscribible, h.1.1.2, h.1.2]

/-- El Art. 60 no pide tiempo de convivencia. Los dos años del Art. 223 del Código Civil son una
presunción para probar que la unión es estable, no un requisito para inscribirla. -/
example : requisitosArt222 ⟨30, true⟩ ⟨28, true⟩ true = true ∧
    presuncionDeEstabilidad 0 = false ∧ unionInscribible 30 28 false = true := by decide

/-! ## Arts. 59 y 63: plazos -/

/-- Art. 59: la autoridad ante la que se efectúa la unión debe remitirla para su registro "en un plazo de
treinta días". -/
def remisionDeLaUnionATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Art. 63: el notario, juez o agente consular notifica "en un plazo no mayor a treinta días, la
terminación de la unión de hecho". -/
def notificacionDeTerminacionATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- Los dos plazos son el general del Art. 19, así que pasarse también es causal de destitución. -/
theorem uniones_siguen_el_plazo_general (d : Nat) :
    remisionDeLaUnionATiempo d = notificacionATiempo .otroActo d ∧
      notificacionDeTerminacionATiempo d = notificacionATiempo .otroActo d ∧
      causalDeDestitucionPorNotificar .otroActo d = !remisionDeLaUnionATiempo d :=
  ⟨rfl, rfl, rfl⟩

example : remisionDeLaUnionATiempo 30 = true ∧ remisionDeLaUnionATiempo 31 = false := by decide

end LeyesEcuador.IdentidadCivil
