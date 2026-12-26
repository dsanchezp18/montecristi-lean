import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.Constitucion.DerechosPoliticos
import LeyesEcuador.Constitucion.Salud

/-!
# Derechos de las personas en movilidad humana (Ley Orgánica de Movilidad Humana, Arts. 13, 15, 21, 39, 40, 49, 52 y 52A)

Autor: Daniel Sánchez

Los derechos que tienen condiciones o cifras: el voto en el exterior y el de las personas extranjeras, los
paquetes que se envían sin aranceles, las causales de vulnerabilidad fuera y dentro del país, la
repatriación de personas y de restos mortales y la atención de emergencia.

Si un hecho está comprobado (una amenaza, una discriminación, la falta de recursos) lo decide la
autoridad, y aquí es un dato.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025; sentencia 13-17-IN/24 para el Art. 52 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

open Constitucion

/-! ## Arts. 13 y 49: voto en el exterior y voto de personas extranjeras -/

/-- Art. 13: las personas ecuatorianas en el exterior "tienen derecho a la participación democrática,
organización política en los diferentes procesos electorales, al voto facultativo, a elegir al Presidente y
Vicepresidente de la República". Quien puede votar y reside en el exterior vota si quiere. -/
def votoEnElExterior (edad : Nat) (enGoceDerechosPoliticos : Bool) : Voto :=
  if enGoceDerechosPoliticos && 16 ≤ edad then .facultativo else .sinDerecho

/-- El Art. 13 da el mismo resultado que el Art. 62 de la Constitución para quien reside en el
exterior. -/
theorem voto_exterior_como_constitucion (e : Elector) (h : e.resideExterior = true) :
    votoEnElExterior e.edad e.enGoceDerechosPoliticos = voto e := by
  unfold votoEnElExterior voto
  by_cases hedad : e.edad < 16
  · have : ¬ 16 ≤ e.edad := by omega
    simp [hedad, this]
  · have : 16 ≤ e.edad := by omega
    cases hg : e.enGoceDerechosPoliticos <;> simp [hedad, this, h]

/-- Art. 49: las personas extranjeras que residan en el Ecuador tienen derecho al voto "siempre que hayan
residido legalmente en el país al menos cinco años". Art. 49: "Las personas visitantes temporales en el
Ecuador no podrán inmiscuirse en asuntos de política interna del Ecuador." -/
def votoDeExtranjero (esResidente : Bool) (aniosDeResidenciaLegal : Nat) : Bool :=
  esResidente && decide (5 ≤ aniosDeResidenciaLegal)

/-- Para una persona residente, el Art. 49 repite el plazo de cinco años del Art. 63 de la Constitución. -/
theorem voto_extranjero_como_constitucion (a : Nat) : votoDeExtranjero true a = tieneVotoExtranjero a := by
  rfl

/-- Una persona visitante no vota, lleve el tiempo que lleve. -/
theorem visitante_no_vota (a : Nat) : votoDeExtranjero false a = false := rfl

/-! ## Art. 15: envío de paquetes -/

/-- Un paquete que una persona ecuatoriana envía a su familia en el Ecuador. -/
structure Paquete where
  gramos : Nat
  valorFOB : Nat
  /-- Bienes de uso para el núcleo familiar radicado en el Ecuador. -/
  usoFamiliar : Bool := true
  /-- La persona que envía se registró en el consulado o representación diplomática. -/
  remitenteRegistrado : Bool := true
  deriving DecidableEq, Repr

/-- Art. 15: hay exención de aranceles "siempre que el peso sea igual o menor a los cuatro kilogramos por
paquete y el valor FOB sea menor o igual a un salario básico unificado, sin límite en el número de envíos".
Vale para los envíos de migrantes "que se hayan registrado para el efecto en los consulados". -/
def paqueteExento (p : Paquete) (salario : Nat) : Bool :=
  p.usoFamiliar && p.remitenteRegistrado && decide (p.gramos ≤ 4000) && decide (p.valorFOB ≤ salario)

/-- Art. 15: hay seguimiento aduanero "cuando el número de paquetes enviados por la misma persona supere los
treinta y seis" en un año. -/
def paquetesConSeguimiento (paquetesEnElAnio : Nat) : Bool := decide (36 < paquetesEnElAnio)

/-- Con el salario básico de 2026: cuatro kilos y US$ 482 no pagan arancel; US$ 482,01 sí. -/
example : (Acuerdos.salarioBasico 2026).map (fun s =>
      (paqueteExento ⟨4000, usd 482, true, true⟩ s, paqueteExento ⟨4000, usd 482 + 1, true, true⟩ s,
        paqueteExento ⟨4001, usd 100, true, true⟩ s)) =
    some (true, false, false) := by decide

/-! ## Arts. 21, 39 y 40: vulnerabilidad en el exterior y repatriación -/

/-- Parentesco con una persona ecuatoriana fallecida en el exterior. -/
inductive Parentesco where
  | consanguinidad (grado : Nat)
  | afinidad (grado : Nat)
  deriving DecidableEq, Repr

/-- Art. 21, numeral 13: "Ser familiar hasta cuarto grado de parentesco por consanguinidad y segundo de
afinidad, de un ecuatoriano que ha fallecido en el exterior". -/
def parentescoDeRepatriacion : Parentesco → Bool
  | .consanguinidad g => decide (g ≤ 4)
  | .afinidad g => decide (g ≤ 2)

/-- Situación de una persona ecuatoriana en el exterior, en tránsito o en destino (Art. 21). -/
structure SituacionEnElExterior where
  sinRecursos : Bool := false
  irregularEnDestino : Bool := false
  amenazaComprobada : Bool := false
  ninoNoAcompanadoOSeparado : Bool := false
  /-- Adulta mayor, embarazada, con discapacidad o con enfermedad catastrófica o de alta complejidad. -/
  grupoPrioritario : Bool := false
  sinTutoresNiFamiliares : Bool := false
  /-- La falta de apoyo o de recursos la pone en grave situación de riesgo. -/
  graveSituacionDeRiesgo : Bool := false
  violenciaIntrafamiliarODeGenero : Bool := false
  discriminacionComprobada : Bool := false
  privadaDeLibertad : Bool := false
  elEstadoReceptorDaDefensor : Bool := false
  indigencia : Bool := false
  explotacionLaboralSinGarantias : Bool := false
  trataOTrafico : Bool := false
  politicasQueLaDejanIndefensa : Bool := false
  catastrofeOConflicto : Bool := false
  familiarFallecido : Option Parentesco := none
  deriving DecidableEq, Repr

/-- Art. 21: la vulnerabilidad se declara "cuando se cumpla al menos con una de las siguientes condiciones",
que son trece. Tres piden además falta de recursos: la 1 ("Se encuentre en situación irregular en el país de
destino y no cuente con los recursos suficientes para retornar al Ecuador"), la 7 ("Se encuentre privado de
la libertad y no cuente con los recursos económicos suficientes para ejercer su derecho a la defensa, siempre
que el Estado receptor no le pueda proveer de un defensor público o de oficio") y la 13, la del familiar.
La 4 pide pertenecer a un grupo prioritario y que, "al no contar con tutores, curadores, familiares o recursos
económicos suficientes se encuentren en grave situación de riesgo". -/
def vulnerableEnElExterior (s : SituacionEnElExterior) : Bool :=
  (s.irregularEnDestino && s.sinRecursos) || s.amenazaComprobada || s.ninoNoAcompanadoOSeparado ||
    (s.grupoPrioritario && (s.sinTutoresNiFamiliares || s.sinRecursos) && s.graveSituacionDeRiesgo) ||
    s.violenciaIntrafamiliarODeGenero || s.discriminacionComprobada ||
    (s.privadaDeLibertad && s.sinRecursos && !s.elEstadoReceptorDaDefensor) || s.indigencia ||
    s.explotacionLaboralSinGarantias || s.trataOTrafico || s.politicasQueLaDejanIndefensa ||
    s.catastrofeOConflicto ||
    (s.sinRecursos && (s.familiarFallecido.map parentescoDeRepatriacion).getD false)

/-- Estar en situación irregular no basta: hace falta además no tener recursos para volver. -/
example : vulnerableEnElExterior { irregularEnDestino := true } = false ∧
    vulnerableEnElExterior { irregularEnDestino := true, sinRecursos := true } = true := by decide

/-- La falta de recursos, por sí sola, no es una de las trece condiciones. -/
example : vulnerableEnElExterior { sinRecursos := true } = false := by decide

/-- Una persona adulta mayor sin dinero suficiente no es vulnerable por eso solo: falta el riesgo grave. -/
example : vulnerableEnElExterior { grupoPrioritario := true, sinRecursos := true } = false ∧
    vulnerableEnElExterior { grupoPrioritario := true, sinRecursos := true, graveSituacionDeRiesgo := true } = true := by
  decide

/-- Situación de una persona ecuatoriana en el exterior que puede volver bajo la tutela del Estado (Art. 39). -/
structure CasoDeRepatriacion where
  privadaDeLibertadConSentenciaEjecutoriada : Bool := false
  ninoOAdolescente : Bool := false
  noAcompanado : Bool := false
  enVulnerabilidad : Bool := false
  trataOTrafico : Bool := false
  /-- Lo calificó la máxima autoridad de movilidad humana. -/
  calificadoComoExcepcional : Bool := false
  enfermedadCatastroficaOTerminal : Bool := false
  emergenciaColectiva : Bool := false
  deriving DecidableEq, Repr

/-- Art. 39: la repatriación es "el regreso al Ecuador bajo la tutela total o parcial del Estado ecuatoriano" y se aplica en seis
casos.

Art. 39, numeral 1: "Las personas privadas de libertad con sentencia ejecutoriada, de acuerdo con los instrumentos internacionales
suscritos por el Ecuador".

Art. 39, numeral 2: niñas, niños y adolescentes "no acompañados o en condición de vulnerabilidad".

Art. 39, numeral 3: "Las víctimas de trata de personas o de tráfico ilícito de migrantes".

Art. 39, numeral 4: el caso "calificado como excepcional por la máxima autoridad de movilidad humana".

Art. 39, numeral 5: "Personas que se encuentran con enfermedades catastróficas o enfermedades terminales".

Art. 39, numeral 6: las afectadas por "graves catástrofes naturales, conflictos internacionales o conflicto armado no internacional u
otros factores que sean causa de emergencia colectiva en el exterior". -/
def aplicaRepatriacion (c : CasoDeRepatriacion) : Bool :=
  c.privadaDeLibertadConSentenciaEjecutoriada || (c.ninoOAdolescente && (c.noAcompanado || c.enVulnerabilidad)) ||
    c.trataOTrafico || c.calificadoComoExcepcional || c.enfermedadCatastroficaOTerminal || c.emergenciaColectiva

/-- A una persona adulta no le basta la vulnerabilidad: su caso tiene que calificarse como excepcional. -/
example : aplicaRepatriacion { enVulnerabilidad := true } = false ∧
    aplicaRepatriacion { enVulnerabilidad := true, ninoOAdolescente := true } = true ∧
    aplicaRepatriacion { enVulnerabilidad := true, calificadoComoExcepcional := true } = true := by decide

/-- Art. 40: "El Estado costeará el servicio de repatriación de cadáveres o restos mortales de las personas
ecuatorianas fallecidas en el extranjero, cuando exista la declaratoria de vulnerabilidad que permita
determinar la falta de recursos económicos suficientes de quien solicita este servicio". -/
def estadoCosteaRepatriacion (fallecidaEcuatoriana vulnerabilidadDeclarada sinRecursos : Bool) : Bool :=
  fallecidaEcuatoriana && vulnerabilidadDeclarada && sinRecursos

/-- Los dos artículos encajan: un familiar dentro del parentesco del Art. 21 y sin recursos cumple una
condición de vulnerabilidad, y con su declaratoria el Estado costea la repatriación. -/
theorem familiar_sin_recursos_repatria (s : SituacionEnElExterior) (p : Parentesco)
    (hf : s.familiarFallecido = some p) (hp : parentescoDeRepatriacion p = true) (hr : s.sinRecursos = true) :
    estadoCosteaRepatriacion true (vulnerableEnElExterior s) s.sinRecursos = true := by
  simp [estadoCosteaRepatriacion, vulnerableEnElExterior, hf, hp, hr]

example : parentescoDeRepatriacion (.consanguinidad 4) = true ∧
    parentescoDeRepatriacion (.consanguinidad 5) = false ∧ parentescoDeRepatriacion (.afinidad 3) = false := by
  decide

/-! ## Arts. 52 y 52A: personas extranjeras en el Ecuador -/

/-- Causales de vulnerabilidad de una persona no nacional en el Ecuador (Art. 52A). -/
structure SituacionEnEcuador where
  irregular : Bool := false
  /-- Volver pone en riesgo su vida, libertad o seguridad, o la de sus familiares directos. -/
  riesgoSiRetorna : Bool := false
  ninoSoloNoAcompanadoOSeparado : Bool := false
  ninoQueEsPadreOMadre : Bool := false
  grupoPrioritario : Bool := false
  /-- Le faltan tutores, curadores, familiares o recursos económicos suficientes. -/
  sinApoyoNiRecursos : Bool := false
  /-- Esa falta la pone en situación de riesgo. -/
  situacionDeRiesgo : Bool := false
  violenciaIntrafamiliarODeGenero : Bool := false
  victimaDeDelitoContraLaIgualdad : Bool := false
  trataOTrafico : Bool := false
  deriving DecidableEq, Repr

/-- Art. 52A: la declaratoria "procede por cualquiera de las siguientes causales". La primera pide las dos
cosas: "Encontrarse en situación migratoria irregular en el Ecuador y no estar en condición de retornar a su
país de origen". La cuarta, que la persona del grupo prioritario "se encuentre en situación de riesgo" por no
contar con apoyo ni recursos. -/
def vulnerableEnEcuador (s : SituacionEnEcuador) : Bool :=
  (s.irregular && s.riesgoSiRetorna) || s.ninoSoloNoAcompanadoOSeparado || s.ninoQueEsPadreOMadre ||
    (s.grupoPrioritario && s.sinApoyoNiRecursos && s.situacionDeRiesgo) || s.violenciaIntrafamiliarODeGenero ||
    s.victimaDeDelitoContraLaIgualdad || s.trataOTrafico

/-- La situación irregular sola no es vulnerabilidad. -/
example : vulnerableEnEcuador { irregular := true } = false ∧
    vulnerableEnEcuador { irregular := true, riesgoSiRetorna := true } = true := by decide

/-- El grupo prioritario sin apoyo tiene que estar además en situación de riesgo. -/
example : vulnerableEnEcuador { grupoPrioritario := true, sinApoyoNiRecursos := true } = false ∧
    vulnerableEnEcuador { grupoPrioritario := true, sinApoyoNiRecursos := true, situacionDeRiesgo := true } = true := by
  decide

/-- Motivo con el que una casa de salud niega la atención. -/
inductive MotivoDeNegativa where
  | nacionalidad
  | situacionMigratoria
  deriving DecidableEq, Repr

/-- Art. 52: las instituciones de salud "no podrán, en ningún caso, negarse a prestar atención de emergencia
en razón de la nacionalidad o la situación migratoria de una persona".

La sentencia 13-17-IN/24 condicionó el Art. 52: la falta de regularidad o de visa tampoco impide la atención
médica que no es de emergencia. Para la nacionalidad, el modelo aplica fuera de la emergencia la igualdad del
Art. 2 de esta ley. Ningún caso admite la negativa (I-3105). -/
def negativaAdmisible (_m : MotivoDeNegativa) (_emergencia : Bool) : Bool := false

/-- En una emergencia, la negativa que prohíbe el Art. 52 es también una negativa prohibida por el Art. 365
de la Constitución, sea cual sea el establecimiento. -/
theorem emergencia_como_constitucion (o : ObligadoArt365) (m : MotivoDeNegativa) :
    negativaAdmisible m true = false ∧
      evaluarArt365 ⟨o, some true, some true⟩ = .negativaProhibida := ⟨rfl, rfl⟩

end LeyesEcuador.MovilidadHumana
