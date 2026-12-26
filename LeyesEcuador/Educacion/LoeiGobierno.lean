import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Recursos, consejos y órganos del sistema educativo (LOEI, Arts. 27, 29 a 31, 33, 35, 36, 38, 40, 42, 43, 45, 47, 137, 138, 140 a 142, 153, 154 y 227)

Autor: Daniel Sánchez

El piso presupuestario de la educación, la composición de los consejos, quién vota en ellos y cuánto
duran sus miembros.
-/

namespace LeyesEcuador.Educacion

open Constitucion (alMenos mayoriaAbsoluta)

/-! ## Art. 27: recursos -/

/-- Art. 27: el Presupuesto General del Estado y la Programación Presupuestaria Cuatrianual "incluirán
una asignación para el sector educación, de mínimo el 6% del Producto Interno Bruto, estimado para los
años fiscales a los que corresponda". Sin redondear. -/
def cumplePisoDeEducacion (asignacion pibEstimado : Centavos) : Bool :=
  alMenos 6 100 asignacion pibEstimado

/-- Art. 27: la asignación "no podrá ser disminuida durante el ejercicio fiscal". -/
def cambioDuranteElEjercicioValido (asignacionInicial asignacionNueva : Centavos) : Bool :=
  decide (asignacionInicial ≤ asignacionNueva)

/-- Ningún cambio válido durante el año hace perder el piso del 6 %. -/
theorem el_piso_se_conserva (a a' p : Centavos) (h : cumplePisoDeEducacion a p = true)
    (hc : cambioDuranteElEjercicioValido a a' = true) : cumplePisoDeEducacion a' p = true := by
  simp only [cumplePisoDeEducacion, alMenos, cambioDuranteElEjercicioValido, decide_eq_true_eq] at *
  have := Nat.mul_le_mul_right 100 hc
  exact Nat.le_trans h this

/-- Art. 27: si el presupuesto anual del sector "no se ejecute en su totalidad, los valores
comprometidos y no devengados, y los no comprometidos se adicionarán automáticamente a la asignación
del siguiente año fiscal." -/
def asignacionDelAnioSiguiente (asignacionPropia presupuestoAnterior devengadoAnterior : Centavos) :
    Centavos :=
  asignacionPropia + (presupuestoAnterior - devengadoAnterior)

/-- Lo no gastado se suma a la asignación del año siguiente y no la reemplaza. -/
theorem saldo_no_reemplaza (a p d : Centavos) : a ≤ asignacionDelAnioSiguiente a p d :=
  Nat.le_add_right _ _

example : asignacionDelAnioSiguiente (usd 1000) (usd 900) (usd 850) = usd 1050 := by decide

/-- Art. 227 (Disposición General Décima Séptima, que en la copia sigue a ese artículo): cada año se suma
"el incremento anual equivalente al 0,5% del Producto Interno Bruto para el sector educación", calculado
"sobre la base del presupuesto inicial o del codificado, el que sea mayor, hasta alcanzar el mínimo
equivalente al 6% del PIB dispuesto en la Constitución". Si la base ya llega al 6 %, no hay incremento
debido. Redondeo hacia abajo (I-01). -/
def asignacionMinimaDelAnio (inicial codificado pib : Centavos) : Centavos :=
  let base := max inicial codificado
  max base (min (base + pib * 5 / 1000) (pib * 6 / 100))

/-- El mínimo del año nunca baja de lo que ya se asignó. -/
theorem minimo_no_retrocede (i c p : Nat) : i ≤ asignacionMinimaDelAnio i c p ∧
    c ≤ asignacionMinimaDelAnio i c p := by
  simp only [asignacionMinimaDelAnio]; omega

/-- Con un producto de US$ 1.000 y US$ 40 para educación, el año siguiente tocan US$ 45, y con US$ 58,
US$ 60: el último tramo es más corto. -/
example : asignacionMinimaDelAnio (usd 40) (usd 39) (usd 1000) = usd 45 := by decide
example : asignacionMinimaDelAnio (usd 58) (usd 58) (usd 1000) = usd 60 := by decide

/-- Art. 27: "El financiamiento de los niveles desconcentrados de gestión y nivel central de la
Autoridad Educativa Nacional, no podrá ser mayor al 10% de la totalidad los egresos permanentes del
sector de la educación." -/
def gastoAdministrativoValido (nivelesCentralYDesconcentrados egresosPermanentes : Centavos) : Bool :=
  decide (nivelesCentralYDesconcentrados * 100 ≤ egresosPermanentes * 10)

example : gastoAdministrativoValido (usd 10) (usd 100) = true := by decide
example : gastoAdministrativoValido (usd 11) (usd 100) = false := by decide

/-! ## Art. 29: ferias en las instituciones -/

/-- Art. 29, literal nn: ferias y casas abiertas "en las instituciones educativas al menos dos veces
al año". -/
def feriasSuficientes (feriasEnElAnio : Nat) : Bool := decide (2 ≤ feriasEnElAnio)

example : feriasSuficientes 1 = false ∧ feriasSuficientes 2 = true := by decide

/-! ## Arts. 30, 31, 33, 35 y 36: Consejo Nacional de Educación -/

/-- Las dos instancias del Consejo Nacional de Educación (Art. 30). -/
inductive InstanciaDelConsejo where
  | consultiva
  | veedora
  deriving Repr, DecidableEq

/-- Art. 31: integran la instancia consultiva el titular de la Autoridad Educativa Nacional, el del
sistema intercultural bilingüe, el del Instituto de Evaluación, el Secretario de Educación Superior,
"Cuatro representantes del sector docente", "Un delegado o delegada de los promotores de la educación
municipal", uno de las organizaciones no gubernamentales y "Cuatro representantes de las
organizaciones nacionales de los estudiantes". Art. 33: integran la veedora "Cuatro representantes de
las organizaciones nacionales de los estudiantes", "Cuatro representantes de las organizaciones
nacionales de los padres de familia", cinco representantes de otros sectores, y "Un representante de
los estudiantes de las universidades públicas y un representante de las universidades
particulares." Puestos por literal, en orden. -/
def puestosPorLiteral : InstanciaDelConsejo → List Nat
  | .consultiva => [1, 1, 1, 1, 4, 1, 1, 4]
  | .veedora => [4, 4, 1, 1, 1, 1, 1, 2]

/-- La consultiva tiene catorce puestos y la veedora quince. -/
theorem puestos_del_consejo :
    (puestosPorLiteral .consultiva).sum = 14 ∧ (puestosPorLiteral .veedora).sum = 15 := by decide

/-- Art. 31, literal a: la Autoridad Educativa Nacional "lo presidirá y tendrá voto dirimente". Art.
36, literal d: el Presidente debe "Ejercer el voto dirimente en caso de empate en la votación de
resoluciones del Pleno". El voto dirimente solo decide los empates. -/
def resolucionAprobada (aFavor enContra : Nat) (dirimenteAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (decide (aFavor = enContra) && dirimenteAFavor)

example : resolucionAprobada 7 7 true = true ∧ resolucionAprobada 7 7 false = false := by decide

/-- Sin empate, el voto dirimente no cambia el resultado. -/
theorem dirimente_solo_en_empate (f c : Nat) (h : f ≠ c) :
    resolucionAprobada f c true = resolucionAprobada f c false := by
  simp [resolucionAprobada, h]

/-- Art. 30: "Las recomendaciones de la instancia veedora no tendrán el carácter vinculante en las
decisiones que legalmente le corresponden tomar a la Autoridad Educativa Nacional". La consultiva tiene
"carácter asesor y consultivo". Ninguna obliga. -/
def recomendacionObliga (_i : InstanciaDelConsejo) : Bool := false

/-- Art. 30: el Consejo "Se reunirá ordinaria y obligatoriamente al menos una vez cada semestre". Recibe
las sesiones ordinarias de cada semestre. -/
def cumpleSesionesOrdinarias (sesionesPorSemestre : List Nat) : Bool :=
  sesionesPorSemestre.all (1 ≤ ·)

/-- Dos sesiones en un semestre no compensan la falta en el otro. -/
example : cumpleSesionesOrdinarias [2, 0] = false ∧ cumpleSesionesOrdinarias [1, 1] = true := by decide

/-- Art. 35: los miembros "serán elegidos para un periodo de cuatro años" y "no percibirán remuneración
o dieta alguna por su participación en el mismo". Años del período y pago. -/
def periodoYDietaDelConsejo : Nat × Centavos := (4, 0)

/-! ## Arts. 38, 40, 42 y 43: niveles de gestión -/

/-- Art. 38: la rectoría "Está conformada por tres niveles de gestión, uno de carácter central y dos de
gestión desconcentrada que son: zonal y distrital." -/
inductive NivelDeGestion where
  | central
  | zonal
  | distrital
  deriving Repr, DecidableEq

/-- Art. 40: los niveles desconcentrados "Están conformadas por los niveles zonales y
distritales". -/
def desconcentrado : NivelDeGestion → Bool
  | .central => false
  | _ => true

/-- Arts. 40 y 42: "El coordinador o coordinadora de la zona donde exista mayoría de un pueblo o
nacionalidad pertenecerá a ese pueblo o nacionalidad." Recibe la nacionalidad mayoritaria de la zona,
si la hay, y la del coordinador. -/
def coordinadorZonalValido (mayoritaria coordinador : Option String) : Bool :=
  match mayoritaria with
  | none => true
  | some n => coordinador == some n

example : coordinadorZonalValido (some "kichwa") (some "kichwa") = true := by decide
example : coordinadorZonalValido (some "shuar") none = false := by decide
example : coordinadorZonalValido none none = true := by decide

/-- Art. 43: "En las ciudades con más de doscientos mil habitantes se podrá crear más de un distrito
educativo intercultural y bilingüe". Hasta esa población, uno solo. -/
def numeroDeDistritosValido (habitantes distritos : Nat) : Bool :=
  decide (distritos ≤ 1) || decide (200000 < habitantes)

example : numeroDeDistritosValido 200000 2 = false := by decide
example : numeroDeDistritosValido 200001 2 = true := by decide

/-! ## Arts. 45 y 47: gobierno escolar -/

/-- Lo que alguien quiere hacer desde el gobierno escolar. -/
inductive ActoDelGobiernoEscolar where
  | veeduriaDeLaGestion
  | manejarFondos
  | administrarElEstablecimiento
  deriving Repr, DecidableEq

/-- Art. 45: "Corresponde al gobierno escolar realizar la veeduría ciudadana de la gestión
administrativa y la rendición social de cuentas." Art. 47: sus miembros "No podrán manejar fondos ni
intervenir en la administración de los establecimientos." -/
def gobiernoEscolarPuede : ActoDelGobiernoEscolar → Bool
  | .veeduriaDeLaGestion => true
  | _ => false

/-- Art. 45: lo preside "la persona designada por voto universal de entre sus miembros para el período
de un año lectivo." Art. 47: "sus miembros no perciben remuneración o dieta por tal servicio". -/
def periodoYDietaDelGobiernoEscolar : Nat × Centavos := (1, 0)

/-- Quien vigila el dinero no lo maneja. -/
theorem vigila_y_no_maneja :
    gobiernoEscolarPuede .veeduriaDeLaGestion = true ∧
      gobiernoEscolarPuede .manejarFondos = false := ⟨rfl, rfl⟩

/-! ## Arts. 137, 138 y 140 a 142: Instituto Nacional de Evaluación Educativa -/

/-- Quién asiste a la Junta Directiva del Instituto. -/
inductive AsistenteDeLaJunta where
  | delegadoDelPresidente
  | delegadoDeEducacionSuperior
  | delegadoDePlanificacion
  | delegadoDeLaAutoridadEducativa
  | directorEjecutivo
  deriving Repr, DecidableEq

/-- Art. 137: la Junta está "compuesta por cuatro miembros", el último de ellos "un delegado de la
Autoridad Educativa Nacional con voz y sin voto." Art. 142, literal b: el Director Ejecutivo participa
"en las sesiones de la Junta Directiva, con derecho a voz, pero sin voto". -/
def votaEnLaJunta : AsistenteDeLaJunta → Bool
  | .delegadoDelPresidente | .delegadoDeEducacionSuperior | .delegadoDePlanificacion => true
  | _ => false

/-- Todos los asistentes. -/
def asistentesDeLaJunta : List AsistenteDeLaJunta :=
  [.delegadoDelPresidente, .delegadoDeEducacionSuperior, .delegadoDePlanificacion,
    .delegadoDeLaAutoridadEducativa, .directorEjecutivo]

/-- De los cuatro miembros votan tres, y la Autoridad Educativa, que es la evaluada, no vota. -/
theorem votan_tres : (asistentesDeLaJunta.filter votaEnLaJunta).length = 3 ∧
    votaEnLaJunta .delegadoDeLaAutoridadEducativa = false := by decide

/-- Requisitos para la Junta y para la terna de Director Ejecutivo. -/
structure PerfilDeEvaluacion where
  cuartoNivelEnAreaAdmitida : Bool
  conocimientosAcreditados : Bool
  aniosDeEjercicioProbo : Nat
  deriving Repr, DecidableEq

/-- Art. 138: para ser miembro de la Junta hay que tener título de cuarto nivel en las áreas que
nombra, acreditar conocimientos y "Haber ejercido su profesión con probidad por un lapso no menor a
diez años." Art. 141: la terna para Director Ejecutivo pide lo mismo, con "un lapso no menor a diez
años", y admite además títulos en "ciencias sociales o ciencias exactas". -/
def cumplePerfilDeEvaluacion (p : PerfilDeEvaluacion) : Bool :=
  p.cuartoNivelEnAreaAdmitida && p.conocimientosAcreditados && decide (10 ≤ p.aniosDeEjercicioProbo)

/-- Art. 140: el Director Ejecutivo "durará cuatro años en el cargo, podrá ser nombrado por un periodo
adicional". Recibe los períodos ya cumplidos. -/
def puedeNombrarseDirectorEjecutivo (periodosCumplidos : Nat) : Bool := decide (periodosCumplidos ≤ 1)

/-- El Director Ejecutivo está en el cargo ocho años como máximo. -/
theorem director_maximo_ocho_anios (p : Nat) (h : puedeNombrarseDirectorEjecutivo p = true) :
    4 * (p + 1) ≤ 8 := by
  simp only [puedeNombrarseDirectorEjecutivo, decide_eq_true_eq] at h; omega

/-- Art. 140: "En caso de incumplir con sus funciones podrá ser removido del cargo por mayoría simple de
los miembros de la Junta Directiva." Se cuenta sobre los miembros con voto y no
sobre los votos emitidos (I-2303). -/
def remocionDelDirectorAprobada (incumplio : Bool) (aFavor miembrosConVoto : Nat) : Bool :=
  incumplio && mayoriaAbsoluta aFavor miembrosConVoto

/-- Con tres miembros con voto hacen falta dos a favor, aunque los demás se abstengan. -/
example : remocionDelDirectorAprobada true 2 3 = true ∧ remocionDelDirectorAprobada true 1 3 = false ∧
    remocionDelDirectorAprobada false 3 3 = false := by decide

/-! ## Arts. 153 y 154: Consejo Plurinacional -/

/-- Art. 153: los integrantes "durarán en sus funciones dos años, con opción a una reelección por un
período del mismo tiempo, después de lo cual no podrán reelegirse por tercera ocasión." Recibe los
períodos ya cumplidos. -/
def puedeIntegrarElConsejoPlurinacional (periodosCumplidos : Nat) : Bool :=
  decide (periodosCumplidos ≤ 1)

example : puedeIntegrarElConsejoPlurinacional 1 = true := by decide
example : puedeIntegrarElConsejoPlurinacional 2 = false := by decide

/-- Art. 154: el Consejo Plurinacional sesiona "extraordinariamente a petición de la mayoría absoluta de
sus integrantes, o cuando lo convoque la Autoridad Educativa Nacional." -/
def sesionExtraordinariaValida (peticionarios integrantes : Nat) (convocaLaAutoridad : Bool) : Bool :=
  convocaLaAutoridad || mayoriaAbsoluta peticionarios integrantes

example : sesionExtraordinariaValida 10 20 false = false := by decide
example : sesionExtraordinariaValida 11 20 false = true := by decide

end LeyesEcuador.Educacion
