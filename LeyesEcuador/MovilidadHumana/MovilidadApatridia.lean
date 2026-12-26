import LeyesEcuador.MovilidadHumana.MovilidadNaturalizacion

/-!
# Personas apátridas (Ley Orgánica de Movilidad Humana, Arts. 110 a 116)

Autor: Daniel Sánchez

Quién es persona apátrida, cómo se resuelve su solicitud, qué se presume si otro Estado no contesta y qué pasa después
del reconocimiento.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que sustituyó el Art. 111 y agregó el Art. 112A (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

open Constitucion

/-! ## Arts. 110 y 112A: ausencia de nacionalidad y silencio de otro Estado -/

/-- Lo que contestó un Estado con el que la persona tiene un vínculo relevante. -/
inductive RespuestaDelEstado where
  | esNacional
  | noEsNacional
  /-- No contestó; `insistencia` dice si ya se hizo la gestión de insistencia. -/
  | silencio (insistencia : Bool)
  deriving DecidableEq, Repr

/-- Si el Estado consultado la considera nacional; `none` si todavía no se sabe.

Art. 112A: si no hay respuesta, "se realizará una gestión de insistencia. De persistir la falta de respuesta, se
presumirá que la persona solicitante no es considerada como nacional por dicho Estado". -/
def consideradaNacional : RespuestaDelEstado → Option Bool
  | .esNacional => some true
  | .noEsNacional => some false
  | .silencio insistencia => if insistencia then some false else none

/-- Causales del Art. 111 que excluyen de la protección. -/
structure ExclusionDeApatridia where
  delitoInternacional : Bool := false
  delitoGraveNoPoliticoFueraYAntes : Bool := false
  actosContraNacionesUnidas : Bool := false
  deriving DecidableEq, Repr

/-- Art. 111: "Será excluida de esta protección la persona que" cometió un delito internacional, "un delito grave de
carácter no político" fuera del país antes de su admisión, o "Sea responsable de actos contrarios a los propósitos y
principios de las Naciones Unidas". -/
def excluidaDeApatridia (e : ExclusionDeApatridia) : Bool :=
  e.delitoInternacional || e.delitoGraveNoPoliticoFueraYAntes || e.actosContraNacionesUnidas

/-- Art. 110: es apátrida "toda persona que no sea considerada como nacional por ningún Estado, conforme a su
legislación". Se consulta a los Estados con vínculo relevante; hace falta que ninguno la considere nacional, que esté en
el Ecuador y que no haya una causal de exclusión.

`respuestas` lleva una entrada por cada Estado con vínculo relevante. Si está vacía, porque la persona no autorizó la
consulta, es refugiada o no tiene esos vínculos, la falta de nacionalidad tiene que haberse comprobado por otra vía
(`verificadaPorOtraVia`). -/
def seReconoceApatrida (respuestas : List RespuestaDelEstado) (verificadaPorOtraVia enElEcuador : Bool)
    (e : ExclusionDeApatridia) : Bool :=
  enElEcuador && !excluidaDeApatridia e && (!respuestas.isEmpty || verificadaPorOtraVia) &&
    respuestas.all (fun r => consideradaNacional r == some false)

/-- El silencio repetido cuenta a favor de la persona: tiene el mismo efecto que una respuesta negativa. -/
theorem silencio_repetido_como_negativa (rs : List RespuestaDelEstado) (v t : Bool) (e : ExclusionDeApatridia) :
    seReconoceApatrida (.silencio true :: rs) v t e = seReconoceApatrida (.noEsNacional :: rs) v t e := by
  simp [seReconoceApatrida, consideradaNacional]

/-- Basta un Estado que la considere nacional para que no haya reconocimiento. -/
theorem un_estado_basta (rs : List RespuestaDelEstado) (v t : Bool) (e : ExclusionDeApatridia)
    (h : .esNacional ∈ rs) : seReconoceApatrida rs v t e = false := by
  have : rs.all (fun r => consideradaNacional r == some false) = false := by
    rw [List.all_eq_false]
    exact ⟨.esNacional, h, by decide⟩
  simp [seReconoceApatrida, this]

/-- Sin la insistencia todavía no se presume nada. -/
example : seReconoceApatrida [.silencio false] false true {} = false ∧
    seReconoceApatrida [.silencio true] false true {} = true := by decide

/-- Sin ninguna respuesta no hay reconocimiento, salvo que la falta de nacionalidad se haya comprobado de otro modo. -/
example : seReconoceApatrida [] false true {} = false ∧ seReconoceApatrida [] true true {} = true := by decide

/-- Art. 112A: la consulta se hace si la persona "haya dado su autorización". Art. 112A: "En los casos en los cuales se haya
determinado que la persona solicitante es refugiada, no se realizará la consulta mencionada." -/
def seConsultaAOtrosEstados (autorizo esRefugiada : Bool) : Bool := autorizo && !esRefugiada

/-! ## Arts. 111 y 112: orden y plazo -/

inductive SolicitudDeProteccion where
  | refugio
  | apatridia
  deriving DecidableEq, Repr

/-- Art. 111: si se piden las dos a la vez, "se resolverá primero la solicitud de refugio y posteriormente la solicitud de
apatridia". -/
def ordenDeResolucion (pideRefugio pideApatridia : Bool) : List SolicitudDeProteccion :=
  (if pideRefugio then [.refugio] else []) ++ (if pideApatridia then [.apatridia] else [])

/-- Primero el refugio, después la apatridia. -/
example : ordenDeResolucion true true = [.refugio, .apatridia] := by decide

/-- Art. 112: el procedimiento sumario, con una entrevista, resuelve "en un plazo máximo de ciento días el reconocimiento
de la persona apátrida". Días de calendario. -/
def apatridiaResueltaATiempo (dias : Nat) : Bool := decide (dias ≤ 100)

/-! ## Arts. 113 a 115: efectos -/

/-- Art. 113: mientras se tramita la solicitud o cuando ya hay reconocimiento, "no se le impondrá sanción por motivo de
ingreso o permanencia irregular al país". -/
def sancionableSiApatrida (solicitudEnTramite reconocida porIngresoOPermanenciaIrregular : Bool) : Bool :=
  !((solicitudEnTramite || reconocida) && porIngresoOPermanenciaIrregular)

/-- Art. 114: "Transcurridos los primeros dos años como apátrida, la persona protegida podrá solicitar la renovación de su
visa temporal o podrá acceder a una visa de residencia permanente". -/
def puedeRenovarOAcceder (diasComoApatrida : Nat) : Bool := decide (diasDeAnios 2 ≤ diasComoApatrida)

/-- Cuando puede pedir la residencia permanente ya cumple el tiempo de la carta de naturalización, que puede haberse cumplido
antes: el Art. 114 cuenta desde el reconocimiento y el Art. 71, numeral 2, la permanencia en el país. -/
theorem con_la_permanente_ya_puede_la_carta (diasComoApatrida diasEnElPais : Nat) (h : diasComoApatrida ≤ diasEnElPais)
    (hp : puedeRenovarOAcceder diasComoApatrida = true) : tiempoParaCarta .refugiadaOApatrida diasEnElPais = true := by
  simp only [puedeRenovarOAcceder, tiempoParaCarta, decide_eq_true_eq] at *
  omega

/-- Quien vivía en el país un año antes del reconocimiento puede pedir la carta un año antes que la permanente. -/
example : tiempoParaCarta .refugiadaOApatrida 730 = true ∧ puedeRenovarOAcceder 365 = false := by decide

/-- La persona apátrida que se naturaliza por carta es ecuatoriana según el Art. 8 de la Constitución, sin tener que haber
renunciado a nada. -/
theorem apatrida_naturalizada_es_ecuatoriana (edad : Nat) :
    ecuatoriano { personaNaturalizada .carta edad with otraNacionalidad := false } = true := by
  simp [personaNaturalizada, ecuatoriano, porNaturalizacion]

end LeyesEcuador.MovilidadHumana
