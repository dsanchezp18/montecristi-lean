import LeyesEcuador.LOPDP.LopdpAmbito

/-!
# Tratamiento de datos sensibles (LOPDP, Art. 26)

Autor: Luis Reinoso

El Art. 26 prohíbe tratar datos sensibles salvo en siete circunstancias. Aquí está la
prohibición con sus excepciones, y lo que se sigue de ellas: sin una circunstancia el tratamiento
está prohibido, el fin de archivo o investigación no basta sin las otras tres condiciones, y la
excepción de salud no sirve para otros datos sensibles.

Si cada circunstancia concurre lo decide quien aplica la ley; el modelo la recibe como dato
(I-1804). Que los datos no sensibles se puedan tratar depende de las bases del Art. 7, que están
en `LopdpLegitimidad.lean`.
-/

namespace LeyesEcuador.LOPDP

/-- Lo que se sabe del tratamiento, literal por literal del Art. 26. -/
structure Circunstancias where
  /-- Literal a: "El titular haya dado su consentimiento explícito para el tratamiento de sus
  datos personales, especificándose claramente sus fines." -/
  consentimientoExplicito : Bool := false
  /-- Literal b: obligaciones y derechos "en el ámbito del Derecho laboral y de la seguridad y
  protección social". -/
  laboralOSeguridadSocial : Bool := false
  /-- Literal c: "proteger intereses vitales del titular o de otra persona natural", cuando el
  titular no puede consentir. -/
  interesesVitales : Bool := false
  /-- Literal d: "El tratamiento se refiere a datos personales que el titular ha hecho
  manifiestamente públicos." -/
  manifiestamentePublicos : Bool := false
  /-- Literal e: "El tratamiento se lo realiza por orden de autoridad judicial." -/
  ordenJudicial : Bool := false
  /-- Literal f, primera parte: "fines de archivo en interés público, fines de investigación
  científica o histórica o fines estadísticos". -/
  archivoInvestigacionOEstadistica : Bool := false
  /-- Literal f: "que debe ser proporcional al objetivo perseguido". -/
  proporcional : Bool := false
  /-- Literal f: "respetar en lo esencial el derecho a la protección de datos". -/
  respetaLoEsencial : Bool := false
  /-- Literal f: "establecer medidas adecuadas y específicas para proteger los intereses y
  derechos fundamentales del titular". -/
  medidasAdecuadas : Bool := false
  /-- Literal g: "Cuando el tratamiento de los datos de salud se sujete a las disposiciones
  contenidas en la presente Ley." -/
  saludConformeALaLey : Bool := false
  deriving Repr

/-- Literal f completo: el fin de archivo, investigación o estadística cuenta solo si el
tratamiento es proporcional, respeta lo esencial del derecho y tiene medidas adecuadas (I-1805). -/
def literalF (c : Circunstancias) : Bool :=
  c.archivoInvestigacionOEstadistica && c.proporcional && c.respetaLoEsencial &&
    c.medidasAdecuadas

/-- Si concurre alguna de las circunstancias del Art. 26. El literal g solo vale para datos de
salud (I-1805). -/
def concurreExcepcion (d : TipoDato) (c : Circunstancias) : Bool :=
  c.consentimientoExplicito || c.laboralOSeguridadSocial || c.interesesVitales ||
    c.manifiestamentePublicos || c.ordenJudicial || literalF c ||
    (d == .salud && c.saludConformeALaLey)

/-- Art. 26: "Queda prohibido el tratamiento de datos personales sensibles salvo que concurra
alguna de las siguientes circunstancias". -/
def prohibidoPorElArt26 (d : TipoDato) (c : Circunstancias) : Bool :=
  esSensible d && !concurreExcepcion d c

/-- Sin ninguna circunstancia, tratar un dato sensible está prohibido. -/
theorem sensible_sin_circunstancias_prohibido (d : TipoDato) (h : esSensible d = true) :
    prohibidoPorElArt26 d {} = true := by
  cases d <;> simp_all [prohibidoPorElArt26, concurreExcepcion, literalF, esSensible]

/-- El Art. 26 no prohíbe nada de un dato que no es sensible. -/
theorem no_sensible_no_prohibido (d : TipoDato) (c : Circunstancias) (h : esSensible d = false) :
    prohibidoPorElArt26 d c = false := by
  simp [prohibidoPorElArt26, h]

/-- Un archivo de interés público sin medidas adecuadas no levanta la prohibición: el literal f
pide las cuatro condiciones. -/
theorem archivo_sin_medidas_no_basta (d : TipoDato) (h : esSensible d = true) :
    prohibidoPorElArt26 d
      { archivoInvestigacionOEstadistica := true, proporcional := true,
        respetaLoEsencial := true } = true := by
  cases d <;> simp_all [prohibidoPorElArt26, concurreExcepcion, literalF, esSensible]

/-- Tampoco la levanta un tratamiento que no respeta lo esencial del derecho. -/
theorem archivo_sin_lo_esencial_no_basta (d : TipoDato) (h : esSensible d = true) :
    prohibidoPorElArt26 d
      { archivoInvestigacionOEstadistica := true, proporcional := true,
        medidasAdecuadas := true } = true := by
  cases d <;> simp_all [prohibidoPorElArt26, concurreExcepcion, literalF, esSensible]

/-- Con las cuatro condiciones del literal f, sí. -/
theorem archivo_proporcional_con_medidas_permitido (d : TipoDato) :
    prohibidoPorElArt26 d
      { archivoInvestigacionOEstadistica := true, proporcional := true,
        respetaLoEsencial := true, medidasAdecuadas := true } = false := by
  simp [prohibidoPorElArt26, concurreExcepcion, literalF]

/-- El literal g habla de "los datos de salud": no levanta la prohibición para un dato
biométrico. -/
theorem literal_g_solo_salud :
    prohibidoPorElArt26 .biometrico { saludConformeALaLey := true } = true := rfl

example : prohibidoPorElArt26 .salud { saludConformeALaLey := true } = false := rfl

/-- Que una sesión sea pública no basta por sí solo: el literal d exige que sea el titular quien
hizo públicos los datos (I-1804). Con ese literal, la prohibición se levanta. -/
example : prohibidoPorElArt26 .biometrico { manifiestamentePublicos := true } = false := rfl

end LeyesEcuador.LOPDP
