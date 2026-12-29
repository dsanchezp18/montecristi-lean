import LeyesEcuador.Basico

/-!
# Idiomas, salud y amenaza a los derechos (Constitución, Arts. 2, 50, 85, 87, 98 y 99)

Autor: Daniel Sánchez

Dónde es oficial cada idioma, qué paga quien tiene una enfermedad catastrófica y qué puede hacerse
cuando un derecho está solo amenazado.

La lectura que el texto no fija es I-1832 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 2: idiomas -/

/-- Los idiomas que distingue el Art. 2. -/
inductive Idioma where
  | castellano
  | kichwa
  | shuar
  | otroAncestral
  | extranjero
  deriving Repr, DecidableEq

/-- Art. 2: "El castellano es el idioma oficial del Ecuador; el castellano, el kichwa y el shuar
son idiomas oficiales de relación intercultural." -/
def esDeRelacionIntercultural : Idioma → Bool
  | .castellano | .kichwa | .shuar => true
  | _ => false

/-- Art. 2: "Los demás idiomas ancestrales son de uso oficial para los pueblos indígenas en las
zonas donde habitan y en los términos que fija la ley." Para esos idiomas se piden las dos cosas:
ser de un pueblo indígena y estar en su zona (I-1832). -/
def usoOficial (i : Idioma) (delPuebloIndigena enSuZona : Bool) : Bool :=
  match i with
  | .castellano | .kichwa | .shuar => true
  | .otroAncestral => delPuebloIndigena && enSuZona
  | .extranjero => false

/-- Todo idioma de relación intercultural es oficial en todo el país. -/
theorem intercultural_es_oficial_en_todas_partes (i : Idioma) (p z : Bool)
    (h : esDeRelacionIntercultural i = true) : usoOficial i p z = true := by
  cases i <;> simp_all [esDeRelacionIntercultural, usoOficial]

/-- Fuera de la zona del pueblo, otro idioma ancestral no es de uso oficial. -/
theorem otro_ancestral_solo_en_su_zona (p : Bool) : usoOficial .otroAncestral p false = false := by
  cases p <;> rfl

example : usoOficial .otroAncestral true true = true := by decide

/-! ## Art. 50: enfermedades catastróficas -/

/-- Art. 50: "El Estado garantizará a toda persona que sufra de enfermedades catastróficas o de
alta complejidad el derecho a la atención especializada y gratuita en todos los niveles". Lo que
paga el paciente por la atención especializada que da el Estado. -/
def costoDeAtencionEspecializada (enfermedadCatastroficaODeAltaComplejidad : Bool)
    (precio : Centavos) : Centavos :=
  if enfermedadCatastroficaODeAltaComplejidad then 0 else precio

theorem catastrofica_no_paga (p : Centavos) : costoDeAtencionEspecializada true p = 0 := rfl

/-! ## Arts. 85, 87, 98 y 99: la amenaza a un derecho -/

/-- La situación de un derecho constitucional. -/
inductive SituacionDelDerecho where
  | intacto
  | amenazado
  | vulnerado
  deriving Repr, DecidableEq

/-- Hay violación o amenaza de violación. -/
def vulneradoOAmenazado (s : SituacionDelDerecho) : Bool := s != .intacto

/-- Art. 85, numeral 2: cuando los efectos de una política pública o de un servicio "vulneren o
amenacen con vulnerar derechos constitucionales, la política o prestación deberá reformularse o se
adoptarán medidas alternativas que concilien los derechos en conflicto". Dice si la situación
obliga a una de esas dos salidas. -/
def debeReformularseOSustituirse (s : SituacionDelDerecho) : Bool := vulneradoOAmenazado s

/-- Lo que se hizo con la política cumple el Art. 85, numeral 2: si hay vulneración o amenaza, hace
falta reformularla o adoptar medidas alternativas. -/
def respuestaSuficiente (s : SituacionDelDerecho) (seReformulo medidasAlternativas : Bool) : Bool :=
  !debeReformularseOSustituirse s || seReformulo || medidasAlternativas

/-- Dejar igual una política que amenaza un derecho incumple el Art. 85. -/
theorem amenaza_sin_respuesta_incumple : respuestaSuficiente .amenazado false false = false := rfl

/-- Art. 87: "Se podrán ordenar medidas cautelares conjunta o independientemente de las acciones
constitucionales de protección de derechos, con el objeto de evitar o hacer cesar la violación o
amenaza de violación de un derecho." -/
def cabenMedidasCautelares (s : SituacionDelDerecho) (_hayAccionDeProteccion : Bool) : Bool :=
  vulneradoOAmenazado s

/-- Las medidas cautelares no dependen de que se haya propuesto otra acción. -/
theorem cautelares_independientes (s : SituacionDelDerecho) (a b : Bool) :
    cabenMedidasCautelares s a = cabenMedidasCautelares s b := rfl

/-- Art. 98: el derecho a la resistencia procede "frente a acciones u omisiones del poder público o
de las personas naturales o jurídicas no estatales que vulneren o puedan vulnerar sus derechos
constitucionales". No distingue de quién viene el acto. -/
def cabeResistencia (s : SituacionDelDerecho) (_vieneDelPoderPublico : Bool) : Bool :=
  vulneradoOAmenazado s

/-- Art. 99: la acción ciudadana "se ejercerá en forma individual o en representación de la
colectividad, cuando se produzca la violación de un derecho o la amenaza de su afectación". Y no
"impedirá las demás acciones garantizadas en la Constitución y la ley". -/
def cabeAccionCiudadana (s : SituacionDelDerecho) (_enNombreDeLaColectividad _hayOtraAccion : Bool) :
    Bool :=
  vulneradoOAmenazado s

/-- En los cuatro artículos basta la amenaza: no hay que esperar a que el derecho se viole. -/
theorem basta_la_amenaza (a b : Bool) :
    debeReformularseOSustituirse .amenazado = true
      ∧ cabenMedidasCautelares .amenazado a = true
      ∧ cabeResistencia .amenazado a = true
      ∧ cabeAccionCiudadana .amenazado a b = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Con el derecho intacto no cabe ninguna de las cuatro vías. -/
theorem sin_amenaza_no_cabe (a b : Bool) :
    debeReformularseOSustituirse .intacto = false
      ∧ cabenMedidasCautelares .intacto a = false
      ∧ cabeResistencia .intacto a = false
      ∧ cabeAccionCiudadana .intacto a b = false := ⟨rfl, rfl, rfl, rfl⟩

end LeyesEcuador.Constitucion
