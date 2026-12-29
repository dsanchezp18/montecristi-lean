import LeyesEcuador.Basico

/-!
# Jornada y horas suplementarias (Código del Trabajo, Arts. 47, 55, 61 y 63)

Autor: Daniel Sánchez

Una semana se representa como la lista de horas trabajadas cada día.
-/

namespace LeyesEcuador.CodigoTrabajo

/-- Art. 47: "La jornada máxima de trabajo será de ocho horas diarias, de
manera que no exceda de cuarenta horas semanales, salvo disposición de la ley
en contrario." El segundo inciso (subsuelo) está en `subsueloValido`. -/
def jornadaOrdinariaValida (semana : List Nat) : Bool :=
  semana.all (· ≤ 8) && semana.sum ≤ 40

/-- Art. 47, segundo inciso: "El tiempo máximo de trabajo efectivo en el
subsuelo será de seis horas diarias y solamente por concepto de horas
suplementarias, extraordinarias o de recuperación, podrá prolongarse por una
hora más, con la remuneración y los recargos correspondientes."

Un día de trabajo en el subsuelo se describe por sus horas ordinarias y por
las horas que se agregan por suplementarias, extraordinarias o de
recuperación. -/
def subsueloValido (ordinarias agregadas : Nat) : Bool :=
  ordinarias ≤ 6 && agregadas ≤ 1

/-- En el subsuelo nadie trabaja más de siete horas al día. -/
theorem subsuelo_maximo (ordinarias agregadas : Nat)
    (h : subsueloValido ordinarias agregadas = true) :
    ordinarias + agregadas ≤ 7 := by
  simp only [subsueloValido, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Las horas ordinarias del subsuelo caben en la jornada del Art. 47. -/
theorem subsuelo_ordinarias_caben (ordinarias agregadas : Nat)
    (h : subsueloValido ordinarias agregadas = true) : ordinarias ≤ 8 := by
  simp only [subsueloValido, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 55, numeral 1: "Las horas suplementarias no podrán exceder de
cuatro en un día, ni de doce en la semana". -/
def suplementariasValidas (semana : List Nat) : Bool :=
  semana.all (· ≤ 4) && semana.sum ≤ 12

/-- Con jornada ordinaria y horas suplementarias dentro de la ley, nadie
trabaja más de 52 horas a la semana en días ordinarios. -/
theorem semana_maxima (ordinarias suplementarias : List Nat)
    (ho : jornadaOrdinariaValida ordinarias = true)
    (hs : suplementariasValidas suplementarias = true) :
    ordinarias.sum + suplementarias.sum ≤ 52 := by
  simp only [jornadaOrdinariaValida, suplementariasValidas, Bool.and_eq_true,
    decide_eq_true_eq] at ho hs
  omega

/-- Cuándo se trabajó una hora suplementaria, para el recargo del Art. 55. -/
inductive Franja where
  /-- "durante el día o hasta las 24H00" -/
  | hasta24
  /-- "entre las 24H00 y las 06H00" -/
  | madrugada
  deriving Repr, DecidableEq

/-- Art. 55, numeral 2: recargo de 50 % hasta las 24H00 y de 100 % entre las
24H00 y las 06H00. -/
def recargoSuplementaria : Franja → Nat
  | .hasta24 => 50
  | .madrugada => 100

/-- Art. 55, numeral 4: "El trabajo que se ejecutare el sábado o el domingo
deberá ser pagado con el ciento por ciento de recargo." -/
def recargoFinDeSemana : Nat := 100

/-- Valor hora de trabajo diurno a partir de la remuneración mensual: 30 días
de 8 horas (I-09). La ley solo dice que la base es "la remuneración que
corresponda a la hora de trabajo diurno". -/
def valorHoraDiurna (remuneracionMensual : Centavos) : Centavos :=
  remuneracionMensual / 240

/-- Pago de una hora suplementaria. -/
def pagoHoraSuplementaria (valorHora : Centavos) (f : Franja) : Centavos :=
  valorHora + porcentaje (recargoSuplementaria f) valorHora

/-- Una hora de madrugada vale exactamente el doble. -/
theorem madrugada_doble (valorHora : Centavos) :
    pagoHoraSuplementaria valorHora .madrugada = 2 * valorHora := by
  simp only [pagoHoraSuplementaria, recargoSuplementaria, porcentaje, Centavos]
  omega

/-- Una hora suplementaria nunca vale menos que una hora ordinaria. -/
theorem suplementaria_ge (valorHora : Centavos) (f : Franja) :
    valorHora ≤ pagoHoraSuplementaria valorHora f := by
  simp only [pagoHoraSuplementaria, Centavos]
  omega

/-- Art. 55, numeral 3: "En el trabajo a destajo se tomarán en cuenta para el
recargo de la remuneración las unidades de obra ejecutadas durante las horas
excedentes de las ocho obligatorias". Y: "se aumentará la remuneración
correspondiente a cada unidad en un cincuenta por ciento o en un ciento por
ciento, respectivamente, de acuerdo con la regla anterior." Para calcular el
recargo "se tomará como base el valor de la unidad de la obra realizada durante
el trabajo diurno". -/
def pagoDestajoExcedente (valorUnidad : Centavos) (unidades : Nat)
    (f : Franja) : Centavos :=
  unidades * (valorUnidad + porcentaje (recargoSuplementaria f) valorUnidad)

/-- Una unidad de destajo en horas excedentes se paga como una hora
suplementaria: con el mismo recargo. -/
theorem destajo_una_unidad (valorUnidad : Centavos) (f : Franja) :
    pagoDestajoExcedente valorUnidad 1 f = pagoHoraSuplementaria valorUnidad f := by
  simp [pagoDestajoExcedente, pagoHoraSuplementaria]

/-- Las unidades de madrugada valen el doble. -/
theorem destajo_madrugada (valorUnidad : Centavos) (unidades : Nat) :
    pagoDestajoExcedente valorUnidad unidades .madrugada =
      unidades * (2 * valorUnidad) := by
  simp only [pagoDestajoExcedente, recargoSuplementaria, porcentaje, Centavos]
  have : valorUnidad * 100 / 100 = valorUnidad := Nat.mul_div_cancel _ (by decide)
  rw [this]
  congr 1
  omega

example : subsueloValido 6 1 = true := by decide
example : subsueloValido 7 0 = false := by decide
example : subsueloValido 6 2 = false := by decide
/-- Diez unidades de US$ 1,00 en madrugada pagan US$ 20,00. -/
example : pagoDestajoExcedente (usd 1) 10 .madrugada = usd 20 := by decide
example : jornadaOrdinariaValida [8, 8, 8, 8, 8] = true := by decide
example : jornadaOrdinariaValida [9, 8, 8, 8, 7] = false := by decide
example : suplementariasValidas [4, 4, 4, 0, 0] = true := by decide
example : suplementariasValidas [4, 4, 4, 1, 0] = false := by decide
/-- Un salario de US$ 482 da una hora de US$ 2,00 y una suplementaria hasta
las 24H00 de US$ 3,00. -/
example : pagoHoraSuplementaria (valorHoraDiurna (usd 482)) .hasta24 = 300 := by
  decide

/-! ## Arts. 61 y 63: trabajo efectivo y horas de espera -/

/-- Art. 61: es tiempo de trabajo efectivo "aquel en que el trabajador se halle a disposición de sus superiores o del empleador, cumpliendo órdenes suyas." -/
def esTrabajoEfectivo (aDisposicion cumpliendoOrdenes : Bool) : Bool :=
  aDisposicion && cumpliendoOrdenes

/-- Art. 63: en servicios por reemplazos, el trabajador puede "exigir remuneración por las horas de espera, en caso de omitirse dichos avisos." La hora de espera se paga como la ordinaria, sin recargo (I-3415). -/
def pagoPorHorasDeEspera (seAvisoLaVispera : Bool) (horas : Nat) (valorHora : Centavos) :
    Centavos :=
  if seAvisoLaVispera then 0 else horas * valorHora

end LeyesEcuador.CodigoTrabajo
