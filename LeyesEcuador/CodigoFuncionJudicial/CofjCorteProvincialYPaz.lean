import LeyesEcuador.CodigoFuncionJudicial.CofjCorteNacional
import LeyesEcuador.CodigoFuncionJudicial.CofjErrorInexcusable

/-!
# Cortes provinciales y justicia de paz (Código Orgánico de la Función Judicial, Arts. 206, 207, 208, 210, 211, 247, 248, 249, 250, 251 y 253)

Autor: Daniel Sánchez

Los dos extremos de la justicia ordinaria: la corte provincial, que resuelve las apelaciones, y el juez de
paz, un vecino sin título que decide en equidad los conflictos pequeños.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Arts. 206 a 211: cortes provinciales -/

/-- Quien aspira a una corte provincial. -/
structure AspiranteProvincial where
  persona : Constitucion.Abogado
  /-- Años de abogacía o de docencia universitaria. -/
  aniosDeAbogaciaODocencia : Nat
  /-- Categoría en la carrera judicial, si es juez. -/
  categoria : Option Nat
  deriving Repr

/-- Art. 207: ser ecuatoriano "en goce de los derechos de participación política", "Tener título de abogado
legalmente reconocido en el país" y haber ejercido "la profesión de abogado o la docencia universitaria por el
lapso mínimo de siete años." La sentencia 10-09-IN/22 quitó de este numeral la
tercera categoría que pedía a los jueces de carrera, porque les exigía dos años más que a un abogado. El Art. 45 sigue
pidiéndoles la categoría cinco, y es la regla que se usa (I-2506, I-2538). -/
def puedeConcursarPorProvincial (p : AspiranteProvincial) : Bool :=
  p.persona.ecuatoriano && p.persona.enGoceDerechosPoliticos && p.persona.tituloTercerNivelDerecho &&
    p.persona.probidadNotoria &&
      match p.categoria with
      | none => decide (7 ≤ p.aniosDeAbogaciaODocencia)
      | some c => juezDeCarreraConcursaPorProvincial c

/-- A un abogado de libre ejercicio le bastan siete años; a un juez que hace carrera le toma al menos doce llegar a la
categoría cinco. La carrera judicial tarda cinco años más en abrir la misma puerta. -/
theorem la_carrera_tarda_cinco_anios_mas (c : Nat) (h : juezDeCarreraConcursaPorProvincial c = true) :
    7 + 5 ≤ aniosMinimosHasta c := doce_anios_para_concursar c h

/-- Quien cumple los requisitos de la Corte Nacional y no es juez de carrera cumple los provinciales si al menos siete
de sus años fueron de abogacía o docencia. El Art. 175 cuenta también la judicatura y el Art. 207 no. -/
theorem nacional_incluye_provincial (a : Constitucion.Abogado) (n : Nat) (h : cumpleArt175 a = true) (hn : 7 ≤ n) :
    puedeConcursarPorProvincial ⟨a, n, none⟩ = true := by
  simp only [cumpleArt175, puedeConcursarPorProvincial, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨h.1, hn⟩

/-- Art. 206: las salas provinciales siguen las materias de la Corte Nacional "excepto en materia contencioso
administrativa y contencioso tributaria, que mantendrán la actual estructura de los tribunales distritales." -/
def salaEnCorteProvincial (s : Sala) : Bool := s != .administrativo && s != .tributario

theorem cuatro_salas_provinciales : (salas.filter salaEnCorteProvincial).length = 4 := by decide

/-- Art. 208, numeral 2: tienen fuero de corte provincial, "por infracciones cometidas con ocasión del ejercicio de sus
atribuciones", los gobernadores, prefectos, alcaldes, intendentes de policía, "las juezas y jueces de los
tribunales y juzgados" y los comandantes. Por un hecho ajeno al cargo no hay fuero. -/
def fueroDeCorteProvincial (autoridadDeLaLista conOcasionDelCargo : Bool) : Bool :=
  autoridadDeLaLista && conOcasionDelCargo

/-- Art. 210: el presidente de la corte provincial "Durará dos años en sus funciones. De existir más de una sala, la
elección se efectuará de forma alternativa entre las diversas salas." ¿Puede salir de esta sala? -/
def salaPuedeDarPresidente (numeroDeSalas : Nat) (laAnteriorDioPresidente : Bool) : Bool :=
  decide (numeroDeSalas ≤ 1) || !laAnteriorDioPresidente

/-- Art. 211: al presidente lo subroga "la jueza o el juez más antigua o antiguo, según la fecha de nombramiento", y en
empate, "según el orden de nombramiento". Cada juez es su clave de fecha y su orden. -/
def esMasAntiguo (a b : Nat × Nat) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Con esa regla dos jueces distintos nunca empatan. -/
theorem siempre_hay_mas_antiguo (a b : Nat × Nat) (h : a ≠ b) :
    esMasAntiguo a b = true ∨ esMasAntiguo b a = true := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [esMasAntiguo, decide_eq_true_eq, ne_eq, Prod.mk.injEq] at *
  omega

/-- Art. 208, numeral 6: la homologación de sentencias extranjeras se conoce "en única instancia". Por eso, si hubiera
error inexcusable en ella, declara el órgano superior del Art. 109.2. -/
example : quienDeclara .unicaInstancia .corteProvincial false = some .salaCorteNacional := rfl

/-! ## Arts. 247 a 253: justicia de paz -/

/-- Quien aspira a juez de paz. -/
structure VecinoAspirante where
  mayorDeEdad : Bool
  enGoceDerechosPoliticos : Bool
  primariaCompleta : Bool
  hablaIdiomasDeLaParroquia : Bool
  /-- Años de residencia ininterrumpida. -/
  aniosDeResidencia : Nat
  respetoDeLaComunidad : Bool
  /-- Es prefecto, alcalde, concejal, miembro de junta parroquial, gobernador, militar o policía. -/
  cargoIncompatible : Bool
  parentescoConPrefectoOAlcalde : LOSEP.Vinculo
  /-- Aprobó los cursos de preparación del Consejo de la Judicatura. -/
  aproboLosCursos : Bool
  deriving Repr, DecidableEq

/-- Art. 250: ser mayor de edad en goce de derechos, "Tener como mínimo instrucción primaria completa", "Hablar los
idiomas predominantes en la parroquia", tener domicilio en el lugar "con una residencia ininterrumpida no
menor a tres años" y gozar del respeto de la comunidad. "Para ser jueza o juez de paz no se requiere ser
profesional en derecho." Art. 134: debe además "haber aprobado los cursos de preparación que, para el efecto,
impartirá el Consejo de la Judicatura." Art. 251: no lo puede ser quien ejerza los cargos que enumera ni el
"cónyuge o pariente dentro del cuarto grado de consanguinidad o segundo de afinidad" del prefecto o del alcalde. -/
def puedeSerDePaz (v : VecinoAspirante) : Bool :=
  v.mayorDeEdad && v.enGoceDerechosPoliticos && v.primariaCompleta && v.hablaIdiomasDeLaParroquia &&
    decide (3 ≤ v.aniosDeResidencia) && v.respetoDeLaComunidad && !v.cargoIncompatible &&
    !LOSEP.vinculoDeNepotismo v.parentescoConPrefectoOAlcalde && v.aproboLosCursos

/-- La elección por la comunidad que pide el Art. 189 de la Constitución se suma a los requisitos del Art. 250. -/
theorem de_paz_como_constitucion (v : VecinoAspirante) (h : puedeSerDePaz v = true) :
    Constitucion.puedeSerJuezDePaz (decide (3 ≤ v.aniosDeResidencia)) true = true := by
  simp only [puedeSerDePaz, Bool.and_eq_true] at h
  simp only [Constitucion.puedeSerJuezDePaz, Bool.and_true]
  exact h.1.1.1.1.2

/-- Una concejala no puede ser jueza de paz, ni el primo del alcalde, ni quien no aprobó los cursos. -/
example :
    puedeSerDePaz ⟨true, true, true, true, 10, true, true, .ninguno, true⟩ = false ∧
      puedeSerDePaz ⟨true, true, true, true, 10, true, false, .consanguinidad 4, true⟩ = false ∧
      puedeSerDePaz ⟨true, true, true, true, 10, true, false, .ninguno, false⟩ = false ∧
      puedeSerDePaz ⟨true, true, true, true, 3, true, false, .ninguno, true⟩ = true := by decide

/-- Art. 251, numeral 2: le está prohibido "Ausentarse del ámbito territorial donde ejerce la judicatura por tres meses o
más, o en forma reiterada". -/
def ausenciaProhibida (meses : Nat) (reiterada : Bool) : Bool := decide (3 ≤ meses) || reiterada

/-- Lo que llega a un juez de paz. -/
inductive AsuntoDePaz where
  /-- Conflicto individual, comunitario o vecinal sin cuantía. -/
  | vecinal
  /-- Obligación patrimonial, con su monto en centavos. -/
  | patrimonial (monto : Nat)
  | contravencion (privaDeLibertad : Bool)
  | violenciaContraMujeresONinez
  deriving Repr, DecidableEq

/-- Art. 253: conoce conflictos vecinales y "obligaciones patrimoniales de hasta cinco salarios básicos unificados del
trabajador en general", y "las contravenciones que no impliquen privación de la libertad." La violencia contra
mujeres, niños, niñas y adolescentes la remite: "En ningún caso conocerán ni resolverán sobre los mismos." Si
una comunidad indígena ya conoce el caso, se sigue el trámite del Art. 345 y, aceptada la declinación, deja de ser suyo. -/
def competeAlJuezDePaz (sbu : Nat) (pasoALaJusticiaIndigena : Bool) : AsuntoDePaz → Bool
  | .vecinal => !pasoALaJusticiaIndigena
  | .patrimonial m => !pasoALaJusticiaIndigena && decide (m ≤ 5 * sbu)
  | .contravencion priva => !pasoALaJusticiaIndigena && !priva
  | .violenciaContraMujeresONinez => false

/-- En 2026 puede resolver deudas de hasta 2410 dólares. -/
theorem cuantia_de_paz_2026 :
    (Acuerdos.salarioBasico 2026).map (fun s => competeAlJuezDePaz s false (.patrimonial (usd 2410))) = some true ∧
      (Acuerdos.salarioBasico 2026).map
        (fun s => competeAlJuezDePaz s false (.patrimonial (usd 2410 + 1))) = some false := by decide

/-- Un juez de paz nunca encarcela, como manda el Art. 189 de la Constitución. -/
theorem paz_sin_prision (s : Nat) (i : Bool) :
    competeAlJuezDePaz s i (.contravencion true) = false ∧
      Constitucion.puedeDisponerPrivacionLibertad true = false := by
  cases i <;> exact ⟨rfl, rfl⟩

/-- Cómo termina un caso ante el juez de paz. -/
inductive FinDelCasoDePaz where
  | acuerdo
  | resolucionEnEquidad
  deriving Repr, DecidableEq

/-- Art. 247: si las partes no llegan a un acuerdo, el juez "dictará su resolución en equidad". -/
def terminaEnPaz (hayAcuerdo : Bool) : FinDelCasoDePaz :=
  if hayAcuerdo then .acuerdo else .resolucionEnEquidad

/-- Art. 247: acuerdos y resoluciones "tienen efecto de sentencia ejecutoriada y cosa juzgada", y "En ningún caso se podrá
ejecutar apremio personal en las decisiones de la justicia de paz." -/
def efectoDeCosaJuzgada (_f : FinDelCasoDePaz) : Bool := true

def admiteApremioPersonal (_f : FinDelCasoDePaz) : Bool := false

/-- La resolución dictada sin acuerdo vale igual que el acuerdo. -/
theorem equidad_vale_como_acuerdo :
    efectoDeCosaJuzgada (terminaEnPaz true) = efectoDeCosaJuzgada (terminaEnPaz false) := rfl

/-- Art. 247: "No será necesario el patrocinio de una abogada o abogado en las causas que se sustancien ante las judicaturas
de paz." Art. 248: los jueces de paz sirven "a la comunidad de forma voluntaria" y se les reconoce con capacitación y becas. Art. 249: hay juez de paz en
las parroquias rurales "en que lo soliciten los respectivos gobiernos parroquiales". -/
def abogadoObligatorio (anteJuezDePaz : Bool) : Bool := !anteJuezDePaz

end LeyesEcuador.CodigoFuncionJudicial
