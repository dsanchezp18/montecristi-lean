import LeyesEcuador.CodigoTrabajo.Menores

/-!
# Contrato de aprendizaje (Código del Trabajo, Arts. 157 a 168)

Autor: Daniel Sánchez

Duración, remuneración, jornada, separación y cupo de aprendices. Un mes de
duración es un mes calendario y los porcentajes de cupo se comparan sin
redondear (cada comparación es una desigualdad entre enteros).

Quedan sin regla que se pueda calcular los Arts. 160 a 162 (obligaciones), el 163 (causales de despido, que son
juicios sobre faltas graves e incapacidad), el 166 (maestro) y el 167
(promoción por examen).

Los Arts. 157 y 168 y el Art. 165 se contradicen en parte; los teoremas
`aprendizaje_sin_cupo_bajo_siete` y `cupo_sin_valor_bajo_diez` muestran dónde
(I-111 e I-112).
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Arts. 157 y 168: duración y remuneración -/

/-- Duración máxima en meses de un contrato de aprendizaje.

Art. 157: contrato de aprendizaje es aquel por el cual una persona presta
sus servicios "por tiempo determinado, el que no podrá exceder de un año".

"El contrato de aprendizaje de los adolescentes, no durará más de dos años en
el caso del trabajo artesanal y, seis meses en el trabajo industrial u otro
tipo de trabajo."

Art. 168: los contratos de aprendizaje "tendrán una duración máxima de dos
años en caso de trabajo artesanal y de seis meses en el trabajo industrial u
otro tipo de trabajo".

Para un adolescente rigen dos años (artesanal) o seis meses (otro trabajo).
Para un adulto rigen además el año del Art. 157, y vale el menor límite
(I-111). -/
def duracionMaximaAprendizajeMeses (adolescente artesanal : Bool) : Nat :=
  let art168 := if artesanal then 24 else 6
  if adolescente then art168 else min 12 art168

/-- El contrato dura a lo sumo lo que permite la ley. El mes empezado cuenta como mes
entero: seis meses y un día son siete. -/
def duracionValida (adolescente artesanal : Bool) (meses : Nat) : Bool :=
  decide (meses ≤ duracionMaximaAprendizajeMeses adolescente artesanal)

/-- Ningún contrato de aprendizaje de un adulto pasa de un año. -/
theorem adulto_a_lo_mas_un_anio (artesanal : Bool) :
    duracionMaximaAprendizajeMeses false artesanal ≤ 12 := by
  cases artesanal <;> decide

/-- Un aprendiz adolescente de artesanía puede tener un contrato más largo
que un adulto: el texto lo dice así (Art. 157, inciso segundo). -/
theorem adolescente_artesanal_mas_largo :
    duracionMaximaAprendizajeMeses false true <
      duracionMaximaAprendizajeMeses true true := by decide

/-- Arts. 157 y 168: la remuneración del aprendiz "no será inferior al
ochenta por ciento de la que corresponda para el tipo de trabajo, arte u
oficio." Mínimo mensual del aprendiz según lo que gana el adulto. -/
def remuneracionMinimaAprendiz (remuneracionDelAdulto : Centavos) : Centavos :=
  porcentaje 80 remuneracionDelAdulto

/-- El mínimo del aprendiz nunca supera lo que gana el adulto. -/
theorem minima_aprendiz_le (r : Centavos) : remuneracionMinimaAprendiz r ≤ r := by
  simp only [remuneracionMinimaAprendiz, porcentaje, Centavos]
  omega

/-- Un adulto gana US$ 482; el aprendiz, al menos US$ 385,60. -/
example : remuneracionMinimaAprendiz (usd 482) = 38560 := by decide

/-- Art. 168: "Si al vencimiento del plazo de seis meses o dos años, según el
caso, se mantuviere la relación laboral, se convertirá en contrato por tiempo
indefinido." El mes empezado cuenta como mes entero: seis meses y un día son
siete. -/
def contratoPasaAIndefinido (mesesDeRelacion limiteMeses : Nat) : Bool :=
  decide (limiteMeses < mesesDeRelacion)

/-- Un aprendizaje industrial que sigue a los siete meses pasa a indefinido. -/
example : contratoPasaAIndefinido 7 (duracionMaximaAprendizajeMeses true false) = true := by
  decide

/-! ## Art. 159: jornada -/

/-- Art. 159: "La jornada del aprendiz se sujetará a las disposiciones
relativas al trabajo en general y al de menores, en su caso." Si el aprendiz
es adolescente rige el Art. 136; si no, el Art. 47. -/
def jornadaAprendizValida (adolescente : Bool) (semana : List Nat) : Bool :=
  if adolescente then jornadaAdolescenteValida semana else jornadaOrdinariaValida semana

/-- La jornada de un adolescente aprendiz es también válida para cualquier
trabajador. -/
theorem jornada_adolescente_aprendiz_valida_en_general (semana : List Nat)
    (h : jornadaAprendizValida true semana = true) :
    jornadaAprendizValida false semana = true :=
  adolescente_mas_estricta semana h

/-! ## Art. 164: separación del aprendiz -/

/-- Art. 164: "El aprendiz puede justificadamente separarse del trabajo: 1.
Por incumplimiento por parte del empleador de las obligaciones puntualizadas
en las reglas 1, 2, 3 y 4 del artículo 161 de este Código". Solo las reglas 1
a 4 del Art. 161 dan causa: la 5 (preferirle en las vacantes) y la 6
(certificado) no. -/
def incumplimientoDaCausaDeSeparacion (reglaDelArt161 : Nat) : Bool :=
  decide (1 ≤ reglaDelArt161) && decide (reglaDelArt161 ≤ 4)

/-- La preferencia en las vacantes y el certificado no justifican la
separación. -/
example : incumplimientoDaCausaDeSeparacion 5 = false := by decide

example : incumplimientoDaCausaDeSeparacion 6 = false := by decide

/-- Art. 164: "En ambos casos, el aprendiz tendrá derecho a que se le abone un
mes de salario como indemnización." -/
def indemnizacionPorSeparacionJustificada (salarioMensual : Centavos) : Centavos :=
  salarioMensual

/-! ## Art. 165: cupo de aprendices -/

/-- Art. 165: "En toda empresa industrial, manufacturera, fabril o textil,
deberá admitirse, por lo menos, el cinco por ciento de aprendices y cuando
más el quince por ciento sobre el número total de trabajadores. En empresas
donde trabajan menos de veinte obreros, es obligatorio admitir siquiera un
aprendiz." -/
def cupoArt165 (trabajadores aprendices : Nat) : Bool :=
  (decide (20 ≤ trabajadores) || decide (1 ≤ aprendices)) &&
    decide (5 * trabajadores ≤ 100 * aprendices) &&
    decide (100 * aprendices ≤ 15 * trabajadores)

/-- Art. 168: los contratos de aprendizaje "No podrán exceder del diez por
ciento del número de trabajadores de la empresa". -/
def cupoArt168 (trabajadores aprendices : Nat) : Bool :=
  decide (100 * aprendices ≤ 10 * trabajadores)

/-- Con menos de siete trabajadores, el Art. 165 no se puede cumplir: exige
al menos un aprendiz y a la vez no más del quince por ciento. -/
theorem aprendizaje_sin_cupo_bajo_siete {trabajadores : Nat} (h : trabajadores < 7)
    (aprendices : Nat) : cupoArt165 trabajadores aprendices = false := by
  simp only [cupoArt165]
  by_cases h1 : 1 ≤ aprendices
  · have : ¬ 100 * aprendices ≤ 15 * trabajadores := by omega
    simp [this]
  · have : aprendices = 0 := by omega
    subst this
    have : ¬ 20 ≤ trabajadores := by omega
    simp [this]

/-- Con menos de diez trabajadores, los Arts. 165 y 168 no se pueden cumplir a
la vez: con menos de veinte obreros el 165 exige al menos un aprendiz, y el
168 no permite uno solo hasta que la empresa tiene diez trabajadores. -/
theorem cupo_sin_valor_bajo_diez {trabajadores : Nat} (h : trabajadores < 10)
    (aprendices : Nat) :
    (cupoArt165 trabajadores aprendices && cupoArt168 trabajadores aprendices) =
      false := by
  simp only [cupoArt165, cupoArt168]
  by_cases h1 : 1 ≤ aprendices
  · have : ¬ 100 * aprendices ≤ 10 * trabajadores := by omega
    simp [this]
  · have : aprendices = 0 := by omega
    subst this
    have : ¬ 20 ≤ trabajadores := by omega
    simp [this]

/-- Una fábrica de cien trabajadores admite de cinco a diez aprendices
(el tope del Art. 168 es menor que el del 165). -/
example : cupoArt165 100 5 = true := by decide

example : cupoArt165 100 4 = false := by decide

example : (cupoArt165 100 15 && cupoArt168 100 15) = false := by decide

example : (cupoArt165 100 10 && cupoArt168 100 10) = true := by decide

/-- Una fábrica de veinticinco trabajadores admite entre dos y tres
aprendices. -/
example : cupoArt165 25 2 = true := by decide

example : cupoArt165 25 3 = true := by decide

example : cupoArt165 25 4 = false := by decide

/-! ## Art. 158: contenido del contrato -/

/-- Lo que el Art. 158 pide al contrato de aprendizaje. -/
structure ContratoDeAprendizaje where
  oficioYTransferencia : Bool
  duracion : Bool
  salario : Bool
  /-- Si la manutención o el alojamiento corren a cargo del empleador. -/
  hayManutencionACargo : Bool
  condicionesDeManutencionYAsistencia : Bool
  aprendizAdolescente : Bool
  declaracionDeEdad : Bool

/-- Art. 158: "El contrato de aprendizaje deberá contener:" Las condiciones de manutención entran "cuando sean de cargo del empleador" y la declaración de edad, "en el caso de adolescentes". -/
def contratoDeAprendizajeCompleto (c : ContratoDeAprendizaje) : Bool :=
  c.oficioYTransferencia && c.duracion && c.salario
    && (!c.hayManutencionACargo || c.condicionesDeManutencionYAsistencia)
    && (!c.aprendizAdolescente || c.declaracionDeEdad)

end LeyesEcuador.CodigoTrabajo
