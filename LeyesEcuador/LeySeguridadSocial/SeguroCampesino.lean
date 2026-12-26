import LeyesEcuador.LeySeguridadSocial.Salud

/-!
# Seguro Social Campesino (Ley de Seguridad Social, Arts. 15, 128, 131, 132 y 134)

Autor: Daniel Sánchez

El aporte de la familia campesina, quiénes son beneficiarios, el tiempo de
espera para las prestaciones de salud y las pensiones de invalidez y vejez y
el auxilio para funerales.

El Art. 373 de la Constitución crea el seguro social campesino
(`Constitucion/SeguridadSocial.lean`). Aquí se prueba que la ley le da las
mismas prestaciones de salud que al seguro general (Art. 131) con el mismo
tiempo de espera en maternidad, doce meses. En enfermedad espera más: seis
meses (Art. 132) contra tres en el general (Disposición General Tercera,
I-826).

El "salario mínimo de aportación" y su fracción son datos (I-816). Los porcentajes se
redondean hacia abajo (I-01).
-/

namespace LeyesEcuador.LeySeguridadSocial

open Constitucion

/-! ## Art. 15: aporte de la familia campesina -/

/-- Art. 15, inciso cuarto: "La aportación diferenciada de la familia
campesina, protegida por el régimen especial del Seguro Social Campesino, se
calculará entre el dos por ciento (2%) y el tres por ciento (3%) de la fracción
del salario mínimo de aportación de los afiliados en relación de dependencia".
Si un porcentaje, en décimas de punto, cabe en ese rango. -/
def aporteCampesinoValido (porcentajeEnDecimas : Nat) : Bool :=
  20 ≤ porcentajeEnDecimas && porcentajeEnDecimas ≤ 30

/-- Aporte mensual de la familia: el porcentaje, en décimas de punto, sobre la fracción
del salario mínimo de aportación. Art. 15: esa fracción va "en la forma que definirá el
Reglamento General de esta Ley", y llega como dato. -/
def aporteCampesino (fraccionDelSalarioMinimo : Centavos) (porcentajeEnDecimas : Nat) :
    Centavos :=
  fraccionDelSalarioMinimo * porcentajeEnDecimas / 1000

/-- Un aporte válido nunca pasa del 3 % de esa fracción. -/
theorem aporte_campesino_le (s : Nat) {p : Nat} (h : aporteCampesinoValido p = true) :
    aporteCampesino s p ≤ s * 30 / 1000 := by
  simp only [aporteCampesinoValido, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left s h.2)

/-- Con una fracción de US$ 100 y el 2,5 %, el aporte es de US$ 2,50. -/
example : aporteCampesino (usd 100) 25 = 250 := by decide

/-! ## Arts. 128, 131 y 132: beneficiarios y salud -/

/-- Art. 128: los familiares son beneficiarios si están "acreditados al
momento de la afiliación o en algún otro momento anterior a la solicitud de
prestación con una antelación no menor de tres (3) meses". -/
def familiarAcreditado (alMomentoDeLaAfiliacion : Bool) (mesesAntesDeLaSolicitud : Nat) : Bool :=
  alMomentoDeLaAfiliacion || 3 ≤ mesesAntesDeLaSolicitud

example : familiarAcreditado false 2 = false := by decide
example : familiarAcreditado false 3 = true := by decide

/-- Art. 132: tienen derecho a las prestaciones de salud "cuando el afiliado
haya acreditado: a. Seis (6) imposiciones mensuales ininterrumpidas, para
contingencias de enfermedad; y, b. Doce (12) imposiciones mensuales
ininterrumpidas, anteriores al parto, para contingencias de maternidad." "Se
exceptúa del tiempo de espera para contingencia de enfermedad, al campesino
jubilado." La organización que deja de contribuir conserva el derecho "hasta
dos (2) meses posteriores al cese de aportaciones". -/
def derechoSaludCampesino (maternidad : Bool) (imposiciones mesesDesdeElCese : Nat)
    (jubilado : Bool) : Bool :=
  (!maternidad && jubilado) ||
    ((if maternidad then 12 else 6) ≤ imposiciones && mesesDesdeElCese ≤ 2)

/-- Art. 131: el seguro campesino da "las mismas prestaciones del Seguro
General de Salud Individual y Familiar". En maternidad, con el mismo tiempo de espera. -/
theorem campesino_misma_espera_por_maternidad (i m : Nat) :
    derechoSaludCampesino true i m false =
      derechoAPrestacionDeSalud .asistenciaPorMaternidad i m false false := by
  simp [derechoSaludCampesino, derechoAPrestacionDeSalud, imposicionesRequeridas] <;> rfl

/-- En enfermedad, quien tiene derecho en el seguro campesino lo tendría en el general. -/
theorem campesino_no_espera_menos (i m : Nat) (j : Bool)
    (h : derechoSaludCampesino false i m j = true) :
    derechoAPrestacionDeSalud .asistenciaPorEnfermedad i m j false = true := by
  cases j
  · have h' : 6 ≤ i ∧ m ≤ 2 := by simpa [derechoSaludCampesino] using h
    have h3 : 3 ≤ i := by omega
    simp [derechoAPrestacionDeSalud, imposicionesRequeridas, h3, h'.2]
  · simp [derechoAPrestacionDeSalud]

/-- Defecto: con cuatro meses de aportes, el afiliado general tiene atención médica y el
campesino no. La Disposición General Tercera no cambió el Art. 132 (I-826). -/
example : derechoAPrestacionDeSalud .asistenciaPorEnfermedad 4 0 false false = true ∧
    derechoSaludCampesino false 4 0 false = false := by decide

/-- Las contingencias de salud del seguro campesino están cubiertas por el
Art. 373 de la Constitución. -/
theorem salud_campesina_constitucional (c : Contingencia) (h : cubiertaPorSeguroDeSalud c = true) :
    campesinoCubre c = true := by
  cases c <;> simp_all [cubiertaPorSeguroDeSalud, campesinoCubre]

/-! ## Art. 134: pensiones y funerales -/

/-- Art. 134, literal a: "La pensión por invalidez total y permanente se
otorgará sólo al Jefe de familia, en una cuantía equivalente al setenta y cinco
por ciento (75%) del salario mínimo de aportación, por doce mensualidades
durante cada año, siempre que haya aportado un mínimo de sesenta (60)
imposiciones mensuales dentro de este régimen especial". -/
def derechoInvalidezCampesina (jefeDeFamilia : Bool) (imposiciones : Nat) : Bool :=
  jefeDeFamilia && 60 ≤ imposiciones

/-- Art. 134, literal b: la pensión por vejez exige que el jefe de familia
"esté comprendido entre los sesenta y cinco (65) y setenta (70) años de edad y
hubiere completado diez (10) años de aportes. Por cada año de diferimiento de
la jubilación después de los setenta (70) años de edad, se admitirá una rebaja
de un (1) año de aportes, pero en ningún caso menos de cinco (5) años de
aportes". Años de aportes exigidos según la edad. -/
def aniosDeAportesExigidos (edad : Nat) : Nat := max 5 (10 - (edad - 70))

def derechoVejezCampesina (jefeDeFamilia : Bool) (edad aniosDeAportes : Nat) : Bool :=
  jefeDeFamilia && 65 ≤ edad && aniosDeAportesExigidos edad ≤ aniosDeAportes

/-- Hasta los setenta años se exigen diez años de aportes. -/
theorem diez_anios_hasta_70 {e : Nat} (h : e ≤ 70) : aniosDeAportesExigidos e = 10 := by
  simp only [aniosDeAportesExigidos]
  omega

/-- Nunca se exigen menos de cinco años ni más de diez. -/
theorem exigidos_entre_5_y_10 (e : Nat) :
    5 ≤ aniosDeAportesExigidos e ∧ aniosDeAportesExigidos e ≤ 10 := by
  simp only [aniosDeAportesExigidos]
  omega

/-- Con setenta y tres años bastan siete de aportes; desde los setenta y cinco,
cinco. -/
example : aniosDeAportesExigidos 73 = 7 := by decide
example : aniosDeAportesExigidos 80 = 5 := by decide
example : derechoVejezCampesina true 64 30 = false := by decide

/-- Art. 134, literales a y b: la pensión es el 75 % del salario mínimo de
aportación. Literal d: "La pensión por invalidez o vejez, respectivamente, no
será inferior a cien dólares (USD 100), valor que se incrementará de manera
automática en el mismo porcentaje del Salario Básico Unificado cada año."
`piso` es ese mínimo actualizado. -/
def pensionCampesina (salarioMinimoDeAportacion piso : Centavos) : Centavos :=
  max (porcentaje 75 salarioMinimoDeAportacion) piso

/-- El piso de cien dólares actualizado de un año al siguiente con el
incremento del salario básico. -/
def pisoActualizado (pisoAnterior salarioBasicoAnterior salarioBasicoNuevo : Centavos) :
    Centavos :=
  pisoAnterior * salarioBasicoNuevo / salarioBasicoAnterior

/-- Si el salario básico sube, el piso no baja. -/
theorem piso_no_baja (p a n : Nat) (ha : 0 < a) (h : a ≤ n) : p ≤ pisoActualizado p a n := by
  simp only [pisoActualizado]
  exact (Nat.le_div_iff_mul_le ha).2 (Nat.mul_le_mul_left p h)

/-- Con un piso de al menos US$ 100, la pensión no baja de US$ 100. -/
theorem pension_campesina_ge_100 (s p : Centavos) (h : usd 100 ≤ p) :
    usd 100 ≤ pensionCampesina s p :=
  Nat.le_trans h (Nat.le_max_right _ _)

/-- El piso de US$ 100 del año en que pasa el salario básico de US$ 470 a
US$ 482 sube a US$ 102,55. -/
example : pisoActualizado (usd 100) (usd 470) (usd 482) = 10255 := by decide

/-- Art. 134, literal c: "El auxilio para funerales se concederá al
fallecimiento de cualquier miembro afiliado de la familia, en una cuantía
equivalente al veinticinco por ciento (25%) del salario mínimo de
aportación." -/
def auxilioFuneralCampesino (salarioMinimoDeAportacion : Centavos) : Centavos :=
  porcentaje 25 salarioMinimoDeAportacion

/-- El auxilio para funerales es un tercio de la pensión mensual por
porcentaje: 25 % contra 75 %. -/
theorem funeral_tercio_de_la_pension (s : Nat) :
    3 * auxilioFuneralCampesino s ≤ porcentaje 75 s := by
  simp only [auxilioFuneralCampesino, porcentaje, Centavos]
  omega

end LeyesEcuador.LeySeguridadSocial
