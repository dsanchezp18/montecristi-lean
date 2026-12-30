import LeyesEcuador.Basico

/-!
# Competencia ambiental y regularización (COAM, Arts. 161, 166 a 189)

Autor: Daniel Sánchez

Art. 166:

> Todos los casos en los que no exista una autoridad ambiental acreditada.

Quién autoriza un proyecto (Arts. 166 a 169), cómo se acredita un gobierno autónomo (Arts. 170 y
171) y qué se exige según el impacto (Arts. 172 a 189). Lean prueba que sin ningún gobierno
acreditado decide siempre la Autoridad Ambiental Nacional y que un proyecto de un gobierno
provincial nunca lo aprueba él mismo.
-/

namespace LeyesEcuador.CodigoAmbiente

/-! ## Art. 161: normas más rigurosas de los gobiernos autónomos -/

/-- Norma de un gobierno autónomo frente a la nacional, para un límite máximo permisible. -/
structure NormaLocal where
  limiteNacional : Nat
  limiteLocal : Nat
  aprobadaPorLaAutoridadNacional : Bool
  deriving Repr, DecidableEq

/-- Art. 161: los gobiernos competentes, "previo a la aprobación de la Autoridad Ambiental
Nacional", pueden "dictar normas técnicas más rigurosas que las normas nacionales". Un límite
máximo más bajo es más riguroso. -/
def normaLocalAdmisible (n : NormaLocal) : Bool :=
  n.aprobadaPorLaAutoridadNacional && decide (n.limiteLocal < n.limiteNacional)

/-- Ninguna norma local admisible permite contaminar más que la nacional. -/
theorem norma_local_no_relaja (n : NormaLocal) (h : normaLocalAdmisible n = true) :
    n.limiteLocal ≤ n.limiteNacional := by
  simp [normaLocalAdmisible] at h
  exact Nat.le_of_lt h.2

/-! ## Arts. 166 a 168: qué autoridad autoriza -/

inductive Autoridad where
  | nacional
  | provincial
  | municipal
  /-- La acreditada más cercana, en zonas no delimitadas. -/
  | cercana
  deriving Repr, DecidableEq

/-- Quién promueve la obra. Las empresas mixtas siguen la regla del nivel que participa. -/
inductive Promotor where
  | otro
  | juntaParroquial
  | gadMunicipal
  | gadProvincial
  deriving Repr, DecidableEq

/-- Dónde está la obra. -/
inductive Ambito where
  | cantonal
  | noDelimitada
  | variosCantones
  | variosCantonesYProvincias
  | variasProvincias
  deriving Repr, DecidableEq

structure Proyecto where
  promotor : Promotor
  ambito : Ambito
  /-- Art. 166, numeral 1: interés nacional o alto impacto declarado. -/
  interesNacionalOAltoRiesgo : Bool
  enAreaProtegidaIntangibleOPatrimonioForestal : Bool
  plantacionOSistemaAgroforestalDeProduccion : Bool
  sectorEstrategico : Bool
  deriving Repr, DecidableEq

structure Acreditacion where
  municipal : Bool
  provincial : Bool
  cercana : Bool
  deriving Repr, DecidableEq

/-- Art. 166: "La Autoridad Ambiental Nacional tendrá competencia exclusiva" en los proyectos de
los numerales 1 a 4; del numeral 2 salen "las áreas de plantaciones forestales y sistemas
agroforestales de producción", se lee que también en las áreas
protegidas (I-4630). El numeral 5 está en `autoridadCompetente`. -/
def exclusivaNacional (p : Proyecto) : Bool :=
  p.interesNacionalOAltoRiesgo ||
    (p.enAreaProtegidaIntangibleOPatrimonioForestal &&
      !p.plantacionOSistemaAgroforestalDeProduccion) ||
    p.sectorEstrategico || p.promotor == .gadProvincial

private def municipalOProvincial (a : Acreditacion) : Autoridad :=
  if a.municipal then .municipal else if a.provincial then .provincial else .nacional

private def provincialONacional (a : Acreditacion) : Autoridad :=
  if a.provincial then .provincial else .nacional

/-- Art. 168: regla según la circunscripción. Numeral 2: "En las zonas no delimitadas, la
Autoridad Ambiental Competente será la que se encuentre más cercana al proyecto, obra o
actividad, de estar acreditada". -/
def porTerritorio (a : Acreditacion) : Ambito → Autoridad
  | .cantonal => municipalOProvincial a
  | .noDelimitada => if a.cercana then .cercana else .nacional
  | .variosCantones => provincialONacional a
  | .variosCantonesYProvincias => .nacional
  | .variasProvincias => .nacional

/-- Arts. 166 a 168. La competencia exclusiva va primero. Art. 167, numeral 2: la obra de un
municipio pasa al "Gobierno Autónomo Descentralizado Provincial acreditado; caso contrario, le
corresponderá a la Autoridad Ambiental Nacional". Si el territorio del Art. 168 excede al
provincial, decide la nacional también para las obras de parroquias y municipios (I-3900). -/
def autoridadCompetente (p : Proyecto) (a : Acreditacion) : Autoridad :=
  if exclusivaNacional p then .nacional
  else match p.ambito with
    | .variosCantonesYProvincias => .nacional
    | .variasProvincias => .nacional
    | ambito => match p.promotor with
      | .juntaParroquial => municipalOProvincial a
      | .gadMunicipal => provincialONacional a
      | .gadProvincial => .nacional
      | .otro => porTerritorio a ambito

/-- Art. 166, numeral 4, y Art. 167, numeral 3, coinciden: la obra de un gobierno provincial la
autoriza la Autoridad Ambiental Nacional. -/
theorem obra_provincial_es_nacional (p : Proyecto) (a : Acreditacion)
    (h : p.promotor = .gadProvincial) : autoridadCompetente p a = .nacional := by
  simp [autoridadCompetente, exclusivaNacional, h]

/-- Art. 166, numeral 5: sin autoridad acreditada decide la nacional. -/
theorem sin_acreditados_es_nacional (p : Proyecto) :
    autoridadCompetente p ⟨false, false, false⟩ = .nacional := by
  obtain ⟨pr, am, i, ar, pl, s⟩ := p
  cases pr <;> cases am <;> cases i <;> cases ar <;> cases pl <;> cases s <;> decide

/-- Un municipio acreditado nunca autoriza su propia obra. -/
theorem municipio_no_se_autoriza (p : Proyecto) (a : Acreditacion)
    (h : p.promotor = .gadMunicipal) : autoridadCompetente p a ≠ .municipal := by
  obtain ⟨pr, am, i, ar, pl, s⟩ := p
  obtain ⟨m, v, c⟩ := a
  subst h
  cases am <;> cases i <;> cases ar <;> cases pl <;> cases s <;> cases m <;> cases v <;>
    cases c <;> decide

/-! ## Art. 169: conflictos de competencia -/

inductive Conflicto where
  | entreAcreditadas (determinablePorActividadTerritorioYTiempo : Bool)
  | acreditadaContraNacional
  deriving Repr, DecidableEq

inductive QuienResuelve where
  | reglaDeActividadTerritorioYTiempo
  | autoridadAmbientalNacional
  | organismoDeCompetencias
  deriving Repr, DecidableEq

/-- Art. 169: entre acreditadas "la competencia se definirá en función de la actividad,
territorio y tiempo"; contra la nacional decide "el organismo técnico máximo del Sistema Nacional
de Competencias". -/
def resuelveConflicto : Conflicto → QuienResuelve
  | .entreAcreditadas true => .reglaDeActividadTerritorioYTiempo
  | .entreAcreditadas false => .autoridadAmbientalNacional
  | .acreditadaContraNacional => .organismoDeCompetencias

/-! ## Arts. 170 y 171: acreditación -/

/-- Art. 170: recursos propios, "La disponibilidad de personal capacitado sobre la normativa
ambiental vigente" y uso del Sistema Único de Información Ambiental. -/
def puedeAcreditarse (recursosPropios personalCapacitado usaElSistema : Bool) : Bool :=
  recursosPropios && personalCapacitado && usaElSistema

/-- Art. 171: causales de suspensión. "Se haya incumplido con los requerimientos mínimos para la
acreditación", hallazgos mayores reiterados o "Se haya incumplido la ejecución del Plan de Acción
presentado". Basta una (I-3901). -/
def debeSuspenderse (cumpleRequisitos hallazgosMayoresReiterados incumplioPlan : Bool) : Bool :=
  !cumpleRequisitos || hallazgosMayoresReiterados || incumplioPlan

/-- Quien no puede acreditarse tampoco puede conservar la acreditación. -/
theorem sin_requisitos_se_suspende (r p s h i : Bool) (x : puedeAcreditarse r p s = false) :
    debeSuspenderse (puedeAcreditarse r p s) h i = true := by
  simp [debeSuspenderse, x]

/-! ## Arts. 172, 178, 179 y 183: lo que se exige según el impacto -/

inductive Impacto where
  | noSignificativo
  | bajo
  | mediano
  | alto
  deriving Repr, DecidableEq

inductive Instrumento where
  | guiaDeBuenasPracticas
  | planDeManejo
  | estudioDeImpacto
  deriving Repr, DecidableEq

/-- Art. 178: "Los operadores de actividades cuyo impacto no es significativo, no tendrán
obligación de regularizarse." Los de impacto bajo "requerirán de un plan de manejo ambiental
específico". Art. 179: estudios en "aquellos proyectos, obras y actividades que causan mediano y
alto impacto o riesgo ambiental". -/
def instrumento : Impacto → Instrumento
  | .noSignificativo => .guiaDeBuenasPracticas
  | .bajo => .planDeManejo
  | .mediano => .estudioDeImpacto
  | .alto => .estudioDeImpacto

def debeRegularizarse (i : Impacto) : Bool := i != .noSignificativo

/-- Art. 183: la garantía se exige a las autorizaciones "que requieran de un estudio de impacto
ambiental". "No se exigirá esta garantía o póliza" a las entidades del sector público ni a las
empresas cuyo capital sea público "por lo menos a las dos terceras partes". La regla del Art. 183
se lee así; la frase final del artículo está trunca (I-3902). -/
def requiereGarantia (i : Impacto) (entidadPublica : Bool) (capitalPublico capital : Nat) : Bool :=
  instrumento i == .estudioDeImpacto && !entidadPublica &&
    !decide (0 < capital ∧ 2 * capital ≤ 3 * capitalPublico)

/-- Ni el impacto bajo ni el no significativo exigen garantía. -/
theorem garantia_solo_con_estudio (i : Impacto) (e : Bool) (p c : Nat)
    (h : requiereGarantia i e p c = true) : i = .mediano ∨ i = .alto := by
  cases i <;> simp [requiereGarantia, instrumento] at h ⊢

/-- Con dos tercios de capital público no hay garantía; con un punto menos, sí. -/
example : requiereGarantia .alto false 200 300 = false ∧
    requiereGarantia .alto false 199 300 = true := by decide

/-- Art. 180: los consultores "deberán estar acreditados ante la Autoridad Ambiental Competente y
deberán registrarse en el Sistema Único de Información Ambiental". -/
def consultorHabilitado (acreditado registrado : Bool) : Bool := acreditado && registrado

/-! ## Art. 176: modificaciones del proyecto -/

structure Modificacion where
  esPorSiSolaUnProyectoNuevo : Bool
  /-- Impactos medios o altos no incluidos en la autorización. -/
  impactoMedioOAltoNoIncluido : Bool
  ampliaAreaUOtroSector : Bool
  cambiaElObjetoPrincipal : Bool
  deriving Repr, DecidableEq

inductive Tramite where
  | nuevaRegularizacion
  | estudioComplementario
  | segunNorma
  deriving Repr, DecidableEq

/-- Art. 176: se regulariza de nuevo en los tres casos, pero las actividades adicionales de
mediano o alto impacto "que no implican un cambio del objeto principal del permiso ambiental
otorgado" van por estudio complementario. El numeral 2 cede ante esa regla (I-3903). -/
def tramiteDeModificacion (m : Modificacion) : Tramite :=
  if m.esPorSiSolaUnProyectoNuevo || m.ampliaAreaUOtroSector then .nuevaRegularizacion
  else if m.impactoMedioOAltoNoIncluido then
    if m.cambiaElObjetoPrincipal then .nuevaRegularizacion else .estudioComplementario
  else .segunNorma

theorem ampliar_el_area_regulariza (m : Modificacion) (h : m.ampliaAreaUOtroSector = true) :
    tramiteDeModificacion m = .nuevaRegularizacion := by
  simp [tramiteDeModificacion, h]

/-! ## Art. 184: participación ciudadana -/

/-- Art. 184: "Si del referido proceso de consulta resulta una oposición mayoritaria de la
población respectiva, la decisión de ejecutar o no el proyecto será adoptada por resolución
debidamente motivada". La Corte Constitucional declaró que este artículo no reemplaza la consulta
previa a pueblos y nacionalidades. -/
def puedeEjecutarse (oposicionMayoritaria resolucionMotivadaAFavor requiereConsultaPrevia
    consultaPreviaCumplida : Bool) : Bool :=
  (!oposicionMayoritaria || resolucionMotivadaAFavor) &&
    (!requiereConsultaPrevia || consultaPreviaCumplida)

theorem participacion_no_reemplaza_consulta_previa (o r : Bool) :
    puedeEjecutarse o r true false = false := by
  simp [puedeEjecutarse]

/-! ## Arts. 187 a 189: suspensión y revocatoria -/

/-- Art. 187: procede la suspensión provisional si hay no conformidades por incumplir el plan de
manejo o las normas, "siempre que estas signifiquen afectación". -/
def procedeSuspension (incumplePlanONormas afectaAlAmbiente : Bool) : Bool :=
  incumplePlanONormas && afectaAlAmbiente

/-- Art. 187: las afirmaciones del informe del operador se revisan "en un plazo de hasta diez
días". Días de calendario (I-3904). -/
def revisionDelInformeATiempo (dias : Nat) : Bool := decide (dias ≤ 10)

/-- Art. 188: revocatoria por no conformidades mayores "reiteradas en dos ocasiones, sin que se
hubieren adoptado los correctivos en los plazos dispuestos". Se cuentan dos verificaciones
(I-3905). -/
def procedeRevocatoria (ocasiones : Nat) (corregidasEnPlazo : Bool) : Bool :=
  decide (2 ≤ ocasiones) && !corregidasEnPlazo

example : procedeRevocatoria 1 false = false ∧ procedeRevocatoria 2 false = true ∧
    procedeRevocatoria 2 true = false := by decide

inductive Actividad where
  | cierreYAbandono
  | reparacionIntegral
  | otra
  deriving Repr, DecidableEq

/-- Art. 189: tras la revocatoria el operador no puede hacer nada, "exceptuando las necesarias
para el cumplimiento del plan de cierre y abandono, así como las de reparación integral".
Reanuda solo con "un nuevo proceso de regularización ambiental" en el que demuestre que subsanó
las causales. -/
def permitidaTrasRevocatoria (a : Actividad) (nuevaAutorizacion : Bool) : Bool :=
  nuevaAutorizacion || a != .otra

theorem revocado_solo_cierra_o_repara (a : Actividad)
    (h : permitidaTrasRevocatoria a false = true) :
    a = .cierreYAbandono ∨ a = .reparacionIntegral := by
  cases a <;> simp [permitidaTrasRevocatoria] at h ⊢

end LeyesEcuador.CodigoAmbiente
