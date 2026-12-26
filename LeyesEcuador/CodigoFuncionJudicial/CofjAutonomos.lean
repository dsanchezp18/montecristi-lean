import LeyesEcuador.CodigoFuncionJudicial.CofjInhabilidades

/-!
# Fiscalía, Defensoría Pública y consultorios jurídicos gratuitos (Código Orgánico de la Función Judicial, Arts. 282, 283, 285, 286, 287, 289, 290, 291, 292, 293, 294 y 295)

Autor: Daniel Sánchez

Los dos órganos autónomos de la Función Judicial. El Código es menos exigente que la Constitución con
quien quiere ser Fiscal General: no pide que los diez años sean en materia penal. Se prueba la diferencia y
se aplica la Constitución.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha)

/-! ## Arts. 283 y 287: las dos máximas autoridades -/

/-- Requisitos comunes. Arts. 283 y 287: ser ecuatoriano en goce de derechos, tener título de abogado "y conocimientos en
gestión administrativa", y "Haber ejercido con idoneidad y probidad notorias la profesión de abogada o abogado, la
judicatura o la docencia universitaria por un lapso mínimo de diez años." -/
def requisitosDeAutonomo (a : Constitucion.Abogado) : Bool :=
  a.ecuatoriano && a.enGoceDerechosPoliticos && a.tituloTercerNivelDerecho && a.conocimientosGestion &&
    a.probidadNotoria && decide (10 ≤ a.aniosEjercicio)

/-- Para la Defensoría Pública, el Art. 287 repite el Art. 192 de la Constitución. -/
theorem defensor_como_constitucion (a : Constitucion.Abogado) :
    requisitosDeAutonomo a = Constitucion.cumpleArt192 a := rfl

/-- Art. 283: el Fiscal General según el Código y según el Art. 196 de la Constitución, que pide los diez años en materia
penal. Rigen los dos y prevalece la Constitución (I-2531). -/
def puedeSerFiscalGeneral (a : Constitucion.Abogado) : Bool :=
  requisitosDeAutonomo a && Constitucion.cumpleArt196 a

/-- Un civilista con diez años de ejercicio cumple el Art. 283 y no puede ser Fiscal General. -/
theorem el_codigo_pide_menos :
    ∃ a : Constitucion.Abogado, requisitosDeAutonomo a = true ∧ puedeSerFiscalGeneral a = false :=
  ⟨⟨true, true, true, 10, 0, 10, true, true⟩, by decide, by decide⟩

/-- El requisito que decide es el de la Constitución: quien la cumple cumple también el Código. -/
theorem basta_la_constitucion (a : Constitucion.Abogado) (hp : a.aniosEjercicioPenal ≤ a.aniosEjercicio) :
    puedeSerFiscalGeneral a = Constitucion.cumpleArt196 a := by
  unfold puedeSerFiscalGeneral
  cases h : Constitucion.cumpleArt196 a
  · simp
  · simp only [Constitucion.cumpleArt196, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [requisitosDeAutonomo, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, by omega⟩

/-- Arts. 283 y 287: "El período de funciones será de seis años, sin posibilidad de reelección. Cumplido el período, la
máxima autoridad podrá mantenerse en funciones prorrogadas hasta la designación de su reemplazo." -/
def sigueLaAutoridad (aniosCumplidos : Nat) (reemplazoDesignado : Bool) : Bool :=
  decide (aniosCumplidos < 6) || !reemplazoDesignado

theorem periodos_como_constitucion :
    6 = Constitucion.aniosFiscalGeneral ∧ 6 = Constitucion.aniosDefensorPublico := ⟨rfl, rfl⟩

/-- A diferencia del juez nacional, que cesa de inmediato a los nueve años, un Fiscal General puede seguir después de los
seis mientras no se nombre a otro. -/
example : sigueLaAutoridad 8 false = true ∧ sigueLaAutoridad 6 true = false := by decide

/-- Art. 289: fiscales y defensores no podrán "ocupar otra función pública o privada, salvo la docencia universitaria que la
ejercerán fuera de horario de trabajo." Es la regla del Art. 16 para los jueces. -/
def fiscalPuedeTener (o : OtraOcupacion) (fueraDeHorario : Bool) : Bool :=
  o == .docenciaUniversitaria && fueraDeHorario

theorem fiscal_como_juez (o : OtraOcupacion) (f : Bool) :
    fiscalPuedeTener o f = compatibleConCargoJudicial o f := by
  cases o <;> cases f <;> decide

/-! ## Art. 290: cuando falta la autoridad -/

/-- Causas de ausencia definitiva. -/
inductive AusenciaDefinitiva where
  | muerte
  | renuncia (aceptadaPorLaAsamblea : Bool)
  | incapacidadPermanente (declaradaPorTribunalDeMedicos : Bool)
  | destitucionOPerdidaDeDerechos
  deriving Repr, DecidableEq

/-- Art. 290: son causas la muerte, la "Renuncia aceptada por la Asamblea Nacional", la incapacidad "debidamente comprobada
y declarada por un tribunal de médicos" y la destitución o "la pérdida de los derechos de participación." -/
def faltaDefinitivamente : AusenciaDefinitiva → Bool
  | .muerte => true
  | .renuncia aceptada => aceptada
  | .incapacidadPermanente declarada => declarada
  | .destitucionOPerdidaDeDerechos => true

/-- Renunciar no vacía el cargo mientras la Asamblea no acepte. -/
example : faltaDefinitivamente (.renuncia false) = false := rfl

/-- Art. 290: el concurso empieza "en un plazo máximo de un mes, contado a partir de la fecha en que se ha producido la falta
definitiva." -/
def concursoATiempo (falta inicioDelConcurso : Fecha) : Bool := dentroDeMeses falta 1 inicioDelConcurso

example : concursoATiempo ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩ = true ∧ concursoATiempo ⟨2026, 1, 31⟩ ⟨2026, 3, 1⟩ = false := by
  decide

/-! ## Art. 291: representantes territoriales -/

/-- Art. 291: el representante en cada sección se nombra "por un período de dos años", con título de abogado registrado "y
hallarse por lo menos en la tercera categoría de la respectiva carrera." -/
def puedeRepresentar (tituloRegistrado : Bool) (categoria : Nat) : Bool :=
  tituloRegistrado && concursaPorRepresentacionTerritorial categoria

/-- Es la misma categoría que piden los Arts. 46 y 48: al menos seis años de carrera. -/
theorem representante_seis_anios (t : Bool) (c : Nat) (h : puedeRepresentar t c = true) : 6 ≤ aniosMinimosHasta c := by
  simp only [puedeRepresentar, concursaPorRepresentacionTerritorial, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [aniosMinimosHasta]
  omega

/-! ## Arts. 282, 285 y 286: garantías de quien es investigado o defendido -/

/-- Art. 282, numeral 3: la Fiscalía garantiza la defensa en la investigación, y "Cualquier actuación que viole esta
disposición, carecerá de eficacia probatoria." -/
def actuacionTieneEficacia (defensaCitadaYNotificada : Bool) : Bool := defensaCitadaYNotificada

/-- Es la regla del Art. 76, numeral 4, de la Constitución para la prueba ilícita. -/
theorem sin_defensa_no_hay_prueba :
    actuacionTieneEficacia false = false ∧ Constitucion.pruebaValida true = false := ⟨rfl, rfl⟩

/-- Art. 282, numeral 3: al denunciante y al investigado se les dan copias, y "No se requerirá orden motivada de la o el
juzgador, inclusive en fase de investigación previa." -/
def copiasExigenOrdenJudicial (_esInvestigacionPrevia : Bool) : Bool := false

/-- Arts. 285 y 286: la Defensoría asiste gratis a quienes por "su estado de indefensión o condición económica, social o
cultural, no puedan contratar los servicios de defensa legal"; en lo penal, a quien "carezcan del patrocinio de un
profesional del derecho". -/
def tieneDefensorPublico (esPenal sinAbogado noPuedeContratar : Bool) : Bool :=
  (esPenal && sinAbogado) || noPuedeContratar

/-- En un juicio penal basta no tener abogado, sin probar pobreza. -/
theorem penal_no_exige_pobreza : tieneDefensorPublico true true false = true ∧
    tieneDefensorPublico false true false = false := ⟨rfl, rfl⟩

/-! ## Arts. 292 a 294: consultorios jurídicos gratuitos -/

/-- Art. 292: toda facultad de derecho debe mantener un consultorio gratuito, y las que "no cumplan con esta obligación no
podrán funcionar." -/
def facultadPuedeFuncionar (tieneConsultorio : Bool) : Bool := tieneConsultorio

/-- Art. 293: la Defensoría autoriza y "expedirá un certificado que tendrá validez anual." Art. 294: ante graves anomalías
da un plazo para corregirlas, y "en caso de no hacerlo, se prohibirá su funcionamiento." -/
def consultorioAutorizado (certificado hoy : Fecha) (anomaliasSinSubsanar : Bool) : Bool :=
  dentroDeAnios certificado 1 hoy && !anomaliasSinSubsanar

example : consultorioAutorizado ⟨2026, 3, 1⟩ ⟨2027, 3, 1⟩ false = true ∧
    consultorioAutorizado ⟨2026, 3, 1⟩ ⟨2027, 3, 2⟩ false = false := by decide

/-- El Art. 193 de la Constitución libera a las facultades de acreditarse; el Art. 293 les pide de todos modos el
certificado anual de la Defensoría, igual que a las demás organizaciones. -/
theorem el_codigo_exige_a_las_facultades :
    Constitucion.puedeBrindarDefensaGratuita true false = true ∧
      consultorioAutorizado ⟨2025, 1, 1⟩ ⟨2026, 1, 2⟩ false = false := by decide

/-! ## Art. 295: protección de víctimas y testigos -/

/-- Art. 295, numerales 1, 3 y 4: la aceptación "será voluntaria"; "Para ingresar al programa será necesario que esté en curso
una investigación preprocesal o un proceso penal"; y el riesgo viene de participar en él. -/
def puedeIngresarAlPrograma (acepta investigacionEnCurso riesgoPorParticipar : Bool) : Bool :=
  acepta && investigacionEnCurso && riesgoPorParticipar

/-- Art. 295, numerales 1 y 6: el retiro también es voluntario, y las medidas "subsistirán mientras existan los factores que
las motivaron." La investigación en curso se pide para entrar, no para seguir. -/
def sigueProtegida (acepta riesgoPorParticipar : Bool) : Bool := acepta && riesgoPorParticipar

/-- Nadie queda protegido contra su voluntad. -/
theorem proteccion_voluntaria (i r : Bool) :
    puedeIngresarAlPrograma false i r = false ∧ sigueProtegida false r = false := ⟨rfl, rfl⟩

/-- Terminado el proceso ya no se puede entrar, pero quien está dentro sigue protegido mientras dure el riesgo. -/
example : puedeIngresarAlPrograma true false true = false ∧ sigueProtegida true true = true ∧
    sigueProtegida true false = false := by decide

end LeyesEcuador.CodigoFuncionJudicial
