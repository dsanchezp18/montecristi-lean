import LeyesEcuador.CodigoFuncionJudicial.CofjCorteNacional
import LeyesEcuador.CodigoFuncionJudicial.CofjErrorInexcusable

/-!
# Consejo de la Judicatura (Código Orgánico de la Función Judicial, Arts. 254, 255, 258, 260, 262, 263, 264, 269, 279 y 280)

Autor: Daniel Sánchez

El órgano que nombra, evalúa y sanciona a los jueces. Se escribe cómo se integra, con cuántos votos
decide, quién impone cada sanción y cuánto dura la suspensión preventiva.

La sentencia 10-09-IN/22 condicionó la suspensión preventiva del Art. 269: la dicta el Pleno y no el
Presidente solo. El Art. 269.1, sobre la declaratoria de emergencia, lo agregó la Ley de Integridad Pública
en 2025 y lo quitó la sentencia 52-25-IN/25.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Arts. 254 y 255: qué puede y qué no puede el Consejo -/

/-- Lo que alguien le pide al Consejo de la Judicatura. -/
inductive PedidoAlConsejo where
  | gobernarYAdministrar
  | vigilarYDisciplinar
  | corregirUnaSentencia
  deriving Repr, DecidableEq

/-- Art. 254: es "el órgano único de gobierno, administración, vigilancia y disciplina de la Función Judicial", pero
"En ningún caso, el Consejo de la Judicatura se considerará jerárquicamente superior ni podrá atentar contra la
independencia para ejercer las funciones específicas de las juezas y jueces". -/
def dentroDeSusFunciones : PedidoAlConsejo → Bool
  | .corregirUnaSentencia => false
  | _ => true

/-- Art. 255: sus vocales pueden ir a juicio político por la "Intromisión en el ejercicio de las competencias propias de
los jueces y juezas, fiscales y defensoras y defensores que violen su independencia judicial interna", por
delitos de "concusión, cohecho, peculado y enriquecimiento ilícito" sin condena previa, o por "Manifiesta
inoperancia en el cumplimiento de sus funciones." -/
def cabeJuicioPolitico (intromision delitoDeLaLista inoperanciaManifiesta : Bool) : Bool :=
  intromision || delitoDeLaLista || inoperanciaManifiesta

/-! ## Arts. 258, 260 y 279: integración y requisitos -/

/-- Art. 258: "se integrará por 5 delegados y sus respectivos suplentes", de las ternas de la Corte Nacional, el Fiscal
General, el Defensor Público, la Función Ejecutiva y la Asamblea Nacional, y duran "6 años". -/
def integrantesDelConsejo : Nat := Constitucion.proponentesConsejo.length

theorem consejo_como_constitucion :
    integrantesDelConsejo = Constitucion.delegadosConsejo ∧ 6 = Constitucion.aniosConsejo := ⟨rfl, rfl⟩

/-- Quien aspira a vocal. -/
structure AspiranteAVocal where
  ecuatorianoEnGoceDeDerechos : Bool
  /-- Título de abogado o de una rama afín a las funciones del Consejo. -/
  tituloDeAbogadoOAfin : Bool
  probidadEIdoneidadNotorias : Bool
  aniosDeEjercicio : Nat
  deriving Repr, DecidableEq

/-- Art. 260: "Tener título de abogado reconocido en el país o en las ramas académicas afines a las funciones propias del
Consejo de la Judicatura" y haber ejercido la profesión, la docencia, la judicatura o el servicio judicial "por un
lapso mínimo de diez años." -/
def puedeSerVocal (a : AspiranteAVocal) : Bool :=
  a.ecuatorianoEnGoceDeDerechos && a.tituloDeAbogadoOAfin && a.probidadEIdoneidadNotorias &&
    decide (10 ≤ a.aniosDeEjercicio)

/-- Art. 279: el Director General necesita título de tercer nivel en áreas afines, "acreditar experiencia en
administración" y ejercicio "por un lapso mínimo de cinco años." La mitad que un vocal. -/
def puedeSerDirectorGeneral (a : AspiranteAVocal) (experienciaEnAdministracion : Bool) : Bool :=
  a.ecuatorianoEnGoceDeDerechos && a.tituloDeAbogadoOAfin && experienciaEnAdministracion &&
    a.probidadEIdoneidadNotorias && decide (5 ≤ a.aniosDeEjercicio)

/-- Un vocal con experiencia administrativa podría dirigir el Consejo; con cinco años se puede dirigir y no ser vocal. -/
theorem director_con_menos_anios (a : AspiranteAVocal) (h : puedeSerVocal a = true) :
    puedeSerDirectorGeneral a true = true ∧
      puedeSerVocal ⟨true, true, true, 5⟩ = false ∧
      puedeSerDirectorGeneral ⟨true, true, true, 5⟩ true = true := by
  refine ⟨?_, by decide, by decide⟩
  simp only [puedeSerVocal, puedeSerDirectorGeneral, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨⟨⟨h.1.1.1, h.1.1.2⟩, trivial⟩, h.1.2⟩, by omega⟩

/-! ## Arts. 263 y 264: cómo decide el Pleno -/

/-- Art. 263: "El quórum para la instalación será de tres de sus integrantes. Para todas las decisiones se requiere
mayoría simple. En los casos de empate, el voto de quien presida la sesión será decisorio." El quórum se mide
por los presentes, no por los votos; una abstención no cuenta como voto. Recibe los presentes, los votos a favor
y en contra, y cómo votó quien preside. -/
def plenoAprueba (presentes aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  decide (3 ≤ presentes) && decide (aFavor + enContra ≤ presentes) &&
    (Constitucion.mayoriaSimple aFavor enContra || (decide (aFavor = enContra) && presidenteAFavor))

/-- Con cinco presentes y tres abstenciones, dos votos a favor aprueban. Con dos presentes no hay sesión. -/
example : plenoAprueba 5 2 0 true = true ∧ plenoAprueba 2 2 0 true = false := by decide

/-- Quién preside una sesión del Pleno. -/
inductive PresideElPleno where
  | delegadoDeLaCorteNacional
  | alterno
  | miembroDesignado
  deriving Repr, DecidableEq

/-- Art. 262: preside "la o el Delegado del Presidente de la Corte Nacional de Justicia y, en caso de ausencia o impedimento de este, por su alterno."
Si faltan ambos, "por el Miembro que designe el Pleno." Es quien tiene el voto decisorio del empate. -/
def quienPreside (estaElDelegado estaElAlterno : Bool) : PresideElPleno :=
  if estaElDelegado then .delegadoDeLaCorteNacional else if estaElAlterno then .alterno else .miembroDesignado

example : quienPreside false false = .miembroDesignado := by decide

/-- Art. 264, numeral 14: la destitución necesita "el voto conforme de la mayoría de sus Miembros". Son tres votos de
cinco, aunque asistan menos (I-2529). -/
def plenoDestituye (aFavor : Nat) : Bool := Constitucion.mayoriaAbsoluta aFavor integrantesDelConsejo

/-- Con tres presentes, dos votos bastan para decidir cualquier otra cosa, y no para destituir. -/
theorem dos_votos_no_destituyen (p : Bool) :
    plenoAprueba 3 2 1 p = true ∧ plenoDestituye 2 = false ∧ plenoDestituye 3 = true := by
  cases p <;> decide

/-- Toda destitución aprobada con el quórum mínimo es unánime. -/
theorem destitucion_con_quorum_minimo (f c : Nat) (hq : f + c = 3) (h : plenoDestituye f = true) : c = 0 := by
  have h5 : integrantesDelConsejo = 5 := rfl
  unfold plenoDestituye Constitucion.mayoriaAbsoluta at h
  rw [h5, decide_eq_true_iff] at h
  omega

/-- Autoridad que impone una sanción. -/
inductive QuienSanciona where
  | plenoDelConsejo
  | directorGeneral
  | directorProvincial
  deriving Repr, DecidableEq

/-- Quién sanciona. Art. 264, numerales 11 y 14: el Pleno impone a los jueces y conjueces de la Corte Nacional las
"sanciones disciplinarias de suspensión de funciones sin sueldo, amonestación escrita o multa", y a todos "las
sanciones disciplinarias de destitución". Art. 280, numeral 7: el Director General impone "las sanciones
disciplinarias de suspensión de funciones sin sueldo" a los demás, y nombra entre ellos a los directores
regionales, provinciales y de unidades. Art. 114: contra los jueces y conjueces nacionales, el Director General y
los demás directores, "será el Pleno del Consejo de la Judicatura quien tramite los sumarios e imponga las
sanciones correspondientes." La suspensión de un director regional, provincial o de unidad se deja al Director
General, por el Art. 280 (I-2542). A los demás servidores, las leves las deja el Art. 119 en manos
del director provincial, porque de él se apela (I-2530). -/
def quienSanciona (d : Denunciado) (s : Sancion) : QuienSanciona :=
  match d, s with
  | .juezOConjuezNacional, _ | .directorGeneral, _ => .plenoDelConsejo
  | _, .destitucion => .plenoDelConsejo
  | _, .suspension => .directorGeneral
  | .otro, _ => .directorProvincial
  | _, _ => .plenoDelConsejo

/-- Un director provincial no multa a otro: lo hace el Pleno. Tampoco el Director General se suspende a sí mismo. -/
example : quienSanciona .directorRegionalOProvincial .pecuniaria = .plenoDelConsejo ∧
    quienSanciona .directorRegionalOProvincial .suspension = .directorGeneral ∧
    quienSanciona .directorGeneral .suspension = .plenoDelConsejo ∧
    quienSanciona .otro .pecuniaria = .directorProvincial := by decide

/-- Art. 280, numeral 7: "La resolución de suspensión será susceptible de apelación para ante el Pleno del Consejo de la
Judicatura". Art. 119: las del Pleno no tienen recurso administrativo. -/
def tieneApelacion (q : QuienSanciona) : Bool := q != .plenoDelConsejo

/-- La sanción más grave es la única que un juez de primer nivel no puede apelar dentro del Consejo. -/
theorem solo_la_destitucion_sin_apelacion (s : Sancion) :
    tieneApelacion (quienSanciona .otro s) = false ↔ s = .destitucion := by
  cases s <;> decide

/-! ## Art. 269: la suspensión preventiva -/

/-- Art. 269, numeral 5: "De forma excepcional y como medida preventiva", se suspende sin remuneración "por el plazo máximo de
tres meses" cuando se considere que hubo "infracciones graves o gravísimas previstas en este Código." Según la
sentencia 10-09-IN/22 la dicta el Pleno. -/
def suspensionPreventivaValida (laDictaElPleno motivada : Bool) (f : Falta) (meses : Nat) : Bool :=
  laDictaElPleno && motivada && f != .leve && decide (meses ≤ 3)

/-- El Presidente del Consejo no puede suspender solo a nadie. -/
theorem presidente_solo_no_suspende (m : Bool) (f : Falta) (n : Nat) :
    suspensionPreventivaValida false m f n = false := by simp [suspensionPreventivaValida]

/-- Una falta grave se sanciona con hasta treinta días, pero la suspensión preventiva por la misma falta puede durar tres
meses: la medida previa puede ser más larga que la sanción. -/
theorem preventiva_mas_larga_que_la_sancion :
    suspensionPreventivaValida true true .grave 3 = true ∧ cuantiaValida 0 0 31 .suspension = false := by decide

/-- Art. 269, numeral 5: "En caso de ratificarse la inocencia del servidor, se deberá pagar los sueldos no percibidos". Si
hubo sanción de suspensión, el Código no dice qué pasa con los días que excedan. -/
def devuelveSueldos (inocente : Bool) (sueldoMensual meses : Nat) : Nat :=
  if inocente then sueldoMensual * meses else 0

end LeyesEcuador.CodigoFuncionJudicial
