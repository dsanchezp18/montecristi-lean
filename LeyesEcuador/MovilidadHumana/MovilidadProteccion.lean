import LeyesEcuador.MovilidadHumana.MovilidadNaturalizacion

/-!
# Persona refugiada: renovación, ausencias y fin de la condición (Ley Orgánica de Movilidad Humana, Arts. 105 a 109)

Autor: Daniel Sánchez

La visa de la persona refugiada, los requisitos para renovarla, las causales de exclusión, cesación, cancelación y
revocación del refugio, y las salidas del país.

El Art. 108 se formaliza dos veces. La sentencia 13-17-IN/24 de la Corte Constitucional solo admitió revocar el
refugio por una condena si el delito es grave y constituye una amenaza para la comunidad del país. La ley del
R.O.-7S. 151, 24-X-2025, volvió a escribir la causal sin esas dos condiciones (I-3117).

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Arts. 105, 105A y 105B: visa y renovación -/

/-- Art. 105: "Transcurridos dos años en calidad de refugiado, la persona protegida obligatoriamente debe solicitar la
renovación de su visa de residencia temporal u optar por una visa de residencia permanente." -/
def debeRenovarUOptar (diasComoRefugiada : Nat) : Bool := decide (diasDeAnios 2 ≤ diasComoRefugiada)

/-- A los dos años de refugio, la persona tiene tres caminos: renovar, pedir la residencia permanente (24 meses pasan de
los 21 del Art. 63) o pedir la carta de naturalización (Art. 71). -/
theorem caminos_a_los_dos_anios :
    debeRenovarUOptar 730 = true ∧
      accedeAPermanente { mesesContinuosComoResidente := 24, antesDelVencimiento := true } = true ∧
      tiempoParaCarta .refugiadaOApatrida 730 = true := by decide

/-- Lo que se revisa al renovar la visa de protección internacional. -/
structure Renovacion where
  movimientosMigratorios : Bool := true
  certificadoDeAntecedentes : Bool := true
  salioSinAutorizacion : Bool := false
  fuerzaMayorComprobable : Bool := false
  amenazaSegunPronunciamiento : Bool := false
  condenaEnEcuador : Bool := false
  deriving DecidableEq, Repr

/-- Art. 105A: cinco requisitos; el tercero es "No haber abandonado el territorio ecuatoriano sin la autorización de la
autoridad de movilidad humana, a menos que su ausencia no autorizada sea justificable por motivos de caso fortuito o
fuerza mayor debidamente comprobables". "Si se incumple cualquiera de estos requisitos, el trámite de renovación de la
visa de residencia temporal no podrá continuar". -/
def puedeRenovar (r : Renovacion) : Bool :=
  r.movimientosMigratorios && r.certificadoDeAntecedentes &&
    (!r.salioSinAutorizacion || r.fuerzaMayorComprobable) && !r.amenazaSegunPronunciamiento && !r.condenaEnEcuador

/-- Art. 105B: la falta de renovación oportuna, "sin causa justificada debidamente acreditada, dará lugar a la apertura
de un procedimiento administrativo de revisión del estatus de protección internacional". -/
def abreRevision (renovoATiempo causaJustificada : Bool) : Bool := !renovoATiempo && !causaJustificada

/-! ## Art. 106: exclusión -/

/-- Art. 106: queda excluida la persona sobre la que hay motivos fundados de que cometió un delito contra la paz, de
guerra o contra la humanidad, o un "grave delito común fuera del Estado ecuatoriano, antes de ser admitida como persona
refugiada". Art. 106: "se entenderá como grave delito cuando el ordenamiento jurídico ecuatoriano prevea una sanción
superior a cinco años de privación de la libertad". Se mira la pena máxima del tipo (I-3118). -/
def excluida (delitoInternacional delitoComunFueraYAntes : Bool) (diasDePenaMaxima : Nat) : Bool :=
  delitoInternacional || (delitoComunFueraYAntes && decide (diasDeAnios 5 < diasDePenaMaxima))

example : excluida false true (diasDeAnios 5) = false ∧ excluida false true (diasDeAnios 7) = true := by decide

/-! ## Art. 107: cesación -/

/-- Hechos que hacen cesar la condición de persona refugiada. -/
structure HechosDeCesacion where
  /-- Numerales 1 a 4: se acogió a la protección de su país, recobró su nacionalidad, adquirió otra y goza de su
  protección, o volvió a establecerse en el país que dejó. -/
  recuperoProteccion : Bool := false
  /-- Numerales 5 y 6. -/
  desaparecieronLasCircunstancias : Bool := false
  razonesImperiosasPrevias : Bool := false
  establecidaEnTercerPais : Bool := false
  renovoSuVisa : Bool := true
  autorizacionDeSalida : Bool := true
  /-- Días que pasaron desde que venció la autorización de salida. -/
  diasDeExceso : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 107, numeral 7: la condición cesa "Cuando la persona se haya establecido voluntariamente en un tercer país" y,
además, "No ha renovado su visa de protección internacional", o no tenía autorización de salida o, "teniéndola, ha
sobrepasado su vigencia por más de un mes". Un mes son 30 días (I-3101). -/
def cesaPorTercerPais (h : HechosDeCesacion) : Bool :=
  h.establecidaEnTercerPais && (!h.renovoSuVisa || !h.autorizacionDeSalida || decide (30 < h.diasDeExceso))

/-- Art. 107, numerales 5 y 6: si desaparecieron las circunstancias que motivaron el refugio, cesa "siempre y cuando no
existan razones imperiosas derivadas de persecuciones anteriores por las cuales se reconoció su condición de
refugiada". -/
def cesa (h : HechosDeCesacion) : Bool :=
  h.recuperoProteccion || (h.desaparecieronLasCircunstancias && !h.razonesImperiosasPrevias) || cesaPorTercerPais h

/-- Vivir en un tercer país, con la visa renovada y dentro de la autorización, no hace cesar el refugio. -/
example : cesa { establecidaEnTercerPais := true } = false ∧
    cesa { establecidaEnTercerPais := true, diasDeExceso := 30 } = false ∧
    cesa { establecidaEnTercerPais := true, diasDeExceso := 31 } = true := by decide

/-! ## Art. 108: cancelación y revocación -/

/-- Art. 108: la cancelación procede si el refugio "no debió ser reconocida debido a la inexistencia de los elementos que
configuran tal condición; o, debido a alguna de las causales de exclusión previstas por esta Ley". -/
def cabeCancelacion (faltabanElementos causalDeExclusion : Bool) : Bool := faltabanElementos || causalDeExclusion

/-- Hechos posteriores al reconocimiento (Art. 108). -/
structure HechosPosteriores where
  /-- Delito contra la paz, de guerra o contra la humanidad, o actos contrarios a los principios de las Naciones Unidas. -/
  delitoInternacional : Bool := false
  condenaEjecutoriada : Bool := false
  delitoGrave : Bool := false
  amenazaParaLaComunidad : Bool := false
  /-- Amenaza o riesgo para la seguridad pública según el pronunciamiento oficial. -/
  amenazaSegunPronunciamiento : Bool := false
  deriving DecidableEq, Repr

/-- La revocación según las palabras del Art. 108, numeral 2: basta que "Exista sentencia condenatoria ejecutoriada contra
la persona reconocida como refugiada por el cometimiento de un delito previsto en la ley penal ecuatoriana". -/
def cabeRevocacionPorTexto (h : HechosPosteriores) : Bool :=
  h.delitoInternacional || h.condenaEjecutoriada || h.amenazaSegunPronunciamiento

/-- La revocación con la condición de la sentencia 13-17-IN/24: la condena tiene que ser por un delito grave que constituya
una amenaza para la comunidad del país. Es la lectura que el modelo adopta para el Art. 108 (I-3117). -/
def cabeRevocacion (h : HechosPosteriores) : Bool :=
  h.delitoInternacional || (h.condenaEjecutoriada && h.delitoGrave && h.amenazaParaLaComunidad) ||
    h.amenazaSegunPronunciamiento

/-- La lectura de la Corte nunca revoca más que el texto. -/
theorem corte_no_revoca_mas (h : HechosPosteriores) (hr : cabeRevocacion h = true) :
    cabeRevocacionPorTexto h = true := by
  simp only [cabeRevocacion, cabeRevocacionPorTexto, Bool.or_eq_true, Bool.and_eq_true] at *
  rcases hr with (h1 | h2) | h3
  · simp [h1]
  · simp [h2.1.1]
  · simp [h3]

/-- Las dos lecturas difieren justo cuando la condena es la única causal y al delito le falta gravedad o amenaza. -/
theorem difieren_en_la_condena (h : HechosPosteriores) :
    cabeRevocacionPorTexto h ≠ cabeRevocacion h ↔
      h.condenaEjecutoriada = true ∧ (h.delitoGrave && h.amenazaParaLaComunidad) = false ∧
        h.delitoInternacional = false ∧ h.amenazaSegunPronunciamiento = false := by
  rcases h with ⟨a, b, c, d, e⟩
  revert a b c d e
  decide

/-! ## Art. 109: ausencias del país -/

/-- A dónde viaja la persona refugiada o solicitante. -/
inductive DestinoDelViaje where
  /-- El país donde se produjo el hecho que generó la protección. -/
  | paisDelHechoGenerador
  | otroPais
  deriving DecidableEq, Repr

/-- Un viaje autorizado. -/
structure ViajeAutorizado where
  destino : DestinoDelViaje
  /-- Días de cada viaje anterior a ese destino en los dos últimos años, sin contar la autorización actual. -/
  diasEnDosAnios : List Nat
  /-- Días que concede la autorización actual. -/
  diasConcedidos : Nat
  /-- Días que duró la ausencia actual. -/
  diasUsados : Nat
  deriving DecidableEq, Repr

/-- Art. 109: la autorización es "por un tiempo limitado que no podrá exceder de noventa" días dentro de un lapso de dos
años, "cuando se trate del país donde se produjo el hecho generador de la protección internacional". Los días que concede
la autorización se suman a los de los viajes anteriores. Para los demás países, el tiempo máximo lo fija la autoridad y
la ley no pone un límite. -/
def autorizacionDentroDeLaLey (v : ViajeAutorizado) : Bool :=
  match v.destino with
  | .paisDelHechoGenerador => decide (v.diasEnDosAnios.sum + v.diasConcedidos ≤ 90)
  | .otroPais => true

/-- Art. 109: "La persona que se ausente del país sin la autorización" previa "o exceda el plazo autorizado, será sujeta
de la revisión de su estatus de persona refugiada". `none` si no pidió autorización. -/
def ausenciaAbreRevision : Option ViajeAutorizado → Bool
  | none => true
  | some v => decide (v.diasConcedidos < v.diasUsados)

/-- Un día de exceso abre la revisión del Art. 109, pero no hace cesar el refugio: el Art. 107 pide además establecerse en
un tercer país y más de un mes de exceso. -/
theorem revision_no_es_cesacion :
    ausenciaAbreRevision (some ⟨.otroPais, [], 30, 31⟩) = true ∧
      cesa { establecidaEnTercerPais := true, diasDeExceso := 1 } = false := by decide

/-- Con sesenta días ya viajados se pueden autorizar treinta y no treinta y uno; de entrada, no más de noventa. -/
example : autorizacionDentroDeLaLey ⟨.paisDelHechoGenerador, [60], 30, 30⟩ = true ∧
    autorizacionDentroDeLaLey ⟨.paisDelHechoGenerador, [60], 31, 31⟩ = false ∧
    autorizacionDentroDeLaLey ⟨.paisDelHechoGenerador, [], 120, 0⟩ = false := by decide

end LeyesEcuador.MovilidadHumana
