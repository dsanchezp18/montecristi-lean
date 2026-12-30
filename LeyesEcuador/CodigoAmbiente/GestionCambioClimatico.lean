import LeyesEcuador.Basico

/-!
# Cambio climático y mecanismos de carbono (COAM, Arts. 250 a 254.2)

Autor: Daniel Sánchez

Art. 253.3:

> Este régimen recaerá sobre resultados de mitigación, sin que ello implique apropiación,
> privatización, comercialización o transferencia de servicios ambientales

El texto es el de la Ley Reformatoria del R.O.-5S. 360, 2-IX-2026. Lean prueba que ni un
certificado privado ni el solo registro habilitan el uso de un resultado de mitigación.
-/

namespace LeyesEcuador.CodigoAmbiente

/-! ## Art. 250: vigencia de los instrumentos -/

/-- Art. 250: los instrumentos "serán objeto de procesos de seguimiento, evaluación y
actualización al término de sus respectivas temporalidades", o cuando lo requieran la evidencia
científica, la política nacional o los compromisos internacionales. -/
def debeActualizarse (finDeVigencia hoy : Nat)
    (loRequiereEvidenciaPoliticaOCompromiso : Bool) : Bool :=
  decide (finDeVigencia ≤ hoy) || loRequiereEvidenciaPoliticaOCompromiso

/-! ## Art. 251.1: el Comité Interinstitucional -/

inductive Miembro where
  | autoridadAmbiental
  /-- Las autoridades de las letras b) a o). -/
  | otraAutoridad
  /-- Representante de los gobiernos autónomos, letra p). -/
  | representanteGad
  /-- Entidades que agregue el reglamento, letra q). -/
  | otraEntidad
  | invitado
  deriving Repr, DecidableEq

/-- Art. 251.1: los representantes de los gobiernos autónomos participan "con voz en las materias
de incidencia territorial y con voto en aquellas decisiones relacionadas con la planificación,
implementación y seguimiento de instrumentos climáticos que involucren competencias
concurrentes". Los demás van "en calidad de invitados" (I-3908). -/
def vota (m : Miembro) (instrumentoConCompetenciaConcurrente : Bool) : Bool :=
  match m with
  | .representanteGad => instrumentoConCompetenciaConcurrente
  | .invitado => false
  | _ => true

/-- Art. 251.1: la Autoridad Ambiental Nacional "presidirá el Comité Interinstitucional de Cambio
Climático y tendrá voto dirimente". Decisión por mayoría, a falta del reglamento (I-3909). -/
def seAprueba (aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (decide (aFavor = enContra) && presidenteAFavor)

theorem empate_lo_decide_el_presidente (n : Nat) (p : Bool) : seAprueba n n p = p := by
  simp [seAprueba]

/-! ## Art. 253.1: instrumentos de cooperación -/

inductive Cooperacion where
  | mercadoRegulado
  | mercadoVoluntario
  | enfoqueCooperativo
  | enfoqueDeNoMercado
  deriving Repr, DecidableEq

/-- Art. 253.1, numeral 4: los enfoques de no mercado operan "sin la generación o transferencia de
unidades de carbono". -/
def puedeGenerarUnidades (c : Cooperacion) : Bool := c != .enfoqueDeNoMercado

/-! ## Art. 253.2: salvaguardas y consulta -/

/-- Art. 253.2: los instrumentos "deberán observar salvaguardas ambientales y sociales", y "La
aplicación de salvaguardas ambientales y sociales no sustituirá ni limitará los procesos de
consulta, consentimiento, participación o autorización". -/
def instrumentoClimaticoAdmisible (observaSalvaguardas exigeConsulta consultaCumplida
    exigeConsentimiento consentimientoObtenido : Bool) : Bool :=
  observaSalvaguardas && (!exigeConsulta || consultaCumplida) &&
    (!exigeConsentimiento || consentimientoObtenido)

theorem salvaguardas_no_suplen_la_consulta (s e c : Bool) :
    instrumentoClimaticoAdmisible s true false e c = false := by
  simp [instrumentoClimaticoAdmisible]

/-! ## Arts. 253.3, 254.1 y 254.2: registro, autorización y titularidad -/

structure Resultado where
  certificadoPrivado : Bool
  registradoAnteLaAutoridad : Bool
  autorizadoParaElUso : Bool
  controversiaAcreditadaUOrden : Bool
  suspendido : Bool
  deriving Repr, DecidableEq

/-- Art. 253.3: ningún instrumento privado "podrá ser invocado, por sí solo, como autorización,
reconocimiento, inscripción". Art. 254.1: el registro "no implicará, por sí mismo, autorización
automática para su comercialización". Se exigen registro y autorización, sin suspensión. -/
def puedeUsarse (r : Resultado) : Bool :=
  r.registradoAnteLaAutoridad && r.autorizadoParaElUso && !r.suspendido

theorem certificado_privado_no_basta (r : Resultado) (h : r.registradoAnteLaAutoridad = false) :
    puedeUsarse r = false := by
  simp [puedeUsarse, h]

theorem registro_no_es_autorizacion (r : Resultado) (h : r.autorizadoParaElUso = false) :
    puedeUsarse r = false := by
  simp [puedeUsarse, h]

/-- Art. 254.2: con controversia acreditada u orden de autoridad, la Autoridad Ambiental Nacional
"podrá disponer la anotación preventiva de la controversia o la suspensión temporal de los actos
registrales". Es facultativo. -/
def puedeSuspenderActos (r : Resultado) : Bool := r.controversiaAcreditadaUOrden

/-- Art. 254.2: la titularidad registral corresponde "a quien figure inscrito como titular en el
registro correspondiente". Quién es el dueño material se discute aparte. -/
def titularRegistral (inscrito : Option String) (_duenoMaterialAlegado : String) :
    Option String :=
  inscrito

theorem la_controversia_no_cambia_el_titular (i : Option String) (a b : String) :
    titularRegistral i a = titularRegistral i b := rfl

end LeyesEcuador.CodigoAmbiente
