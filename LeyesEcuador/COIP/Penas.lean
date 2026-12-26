import LeyesEcuador.Basico

/-!
# La pena privativa de libertad (COIP, Arts. 19 a 21, 39, 43, 44, 46, 55, 57 a 59, 140 y 144)

Autor: Daniel Sánchez

Cómo se llega a la pena de una persona: el rango del tipo penal, el efecto de las atenuantes y
agravantes, la tentativa, la complicidad, la reincidencia y la acumulación cuando hay varios
delitos. El techo es de cuarenta años, y de sesenta cuando se acumulan tres o más delitos dolosos
cuyas penas suman más de cuarenta (Arts. 20, 55 y 59, I-545).

Las penas se cuentan en días: un mes son 30 días y un año 365 (I-501). Los tercios y las mitades
se redondean hacia abajo al día (I-502). Los Arts. 140 y 144 (asesinato y homicidio) solo se usan
para ilustrar los rangos; los demás tipos penales no se formalizan uno por uno.
-/

namespace LeyesEcuador.COIP

/-- `n` meses de pena, en días (I-501). -/
def meses (n : Nat) : Nat := 30 * n

/-- `n` años de pena, en días (I-501). -/
def anios (n : Nat) : Nat := 365 * n

/-- El rango de pena privativa de libertad de un tipo penal, en días. -/
structure Rango where
  min : Nat
  max : Nat
  deriving Repr, DecidableEq

/-- Un rango tiene sentido si el mínimo no pasa del máximo. -/
def Rango.bienFormado (r : Rango) : Bool := decide (r.min ≤ r.max)

/-- Art. 19: "Las infracciones se clasifican en delitos y contravenciones." -/
inductive Infraccion where
  | delito
  | contravencion
  deriving Repr, DecidableEq

/-! ## Arts. 58 y 59: clases de pena y duración máxima -/

/-- Art. 58: las penas "son privativas, no privativas de libertad y restrictivas de los derechos
de propiedad". -/
inductive ClasePena where
  | privativa
  | noPrivativa
  | restrictivaDePropiedad
  deriving Repr, DecidableEq

/-- Art. 59: "Las penas privativas de libertad tienen una duración de hasta cuarenta años." -/
def penaMaxima : Nat := anios 40

/-- Art. 59: al acumular tres o más delitos dolosos cuyas penas suman más de cuarenta años, "la pena
resultante no excederá del doble de la pena más grave ni, en ningún caso, de sesenta años". Rige
para hechos desde el 11 de noviembre de 2026 (R.O.-8S. 407). -/
def penaMaximaAcumulada : Nat := anios 60

/-- Una pena privativa de libertad cabe en el Art. 59 si no pasa de cuarenta años. -/
def penaValida (dias : Nat) : Bool := decide (dias ≤ penaMaxima)

/-- Art. 59: "En caso de condena, el tiempo efectivamente cumplido bajo medida cautelar de prisión
preventiva o de arresto domiciliario, se computará en su totalidad a favor de la persona
sentenciada." Días que faltan por cumplir. -/
def penaPorCumplir (impuesta cumplidaComoMedidaCautelar : Nat) : Nat :=
  impuesta - cumplidaComoMedidaCautelar

/-- Cada día de prisión preventiva o arresto domiciliario se descuenta entero. -/
theorem se_descuenta_todo {impuesta cumplida : Nat} (h : cumplida ≤ impuesta) :
    penaPorCumplir impuesta cumplida + cumplida = impuesta := by
  simp only [penaPorCumplir]
  omega

/-- Quien pasó en prisión preventiva más que la pena impuesta no debe nada más. -/
example : penaPorCumplir (anios 1) (anios 2) = 0 := by decide

/-! ## Arts. 20, 21 y 55: varias infracciones -/

/-- La pena más grave de una lista de penas. -/
def masGrave (penas : List Nat) : Nat := penas.foldr max 0

theorem masGrave_le_sum (penas : List Nat) : masGrave penas ≤ penas.sum := by
  induction penas with
  | nil => simp [masGrave]
  | cons a as ih =>
    simp only [masGrave, List.foldr_cons, List.sum_cons] at *
    exact Nat.max_le.2 ⟨Nat.le_add_right a _, Nat.le_trans ih (Nat.le_add_left _ a)⟩

/-- Tope de años de la acumulación. Art. 20: la regla es "sin que la pena acumulada exceda de cuarenta
años, salvo la excepción prevista en el inciso siguiente."

Art. 20: la excepción rige "Cuando concurran tres o más delitos dolosos, autónomos e independientes, y
la suma de las penas privativas de libertad individualmente determinadas para cada uno exceda de
cuarenta años". Ahí el tope es de sesenta. Solo cuentan las penas de los delitos dolosos (I-545). -/
def topeAcumulacion (dolosas : List Nat) : Nat :=
  if 3 ≤ dolosas.length ∧ penaMaxima < dolosas.sum then penaMaximaAcumulada else penaMaxima

/-- Art. 20: "Cuando a una persona se le atribuyan dos o más delitos autónomos e independientes, las
penas se acumularán hasta un máximo equivalente al doble de la pena más grave". Las penas se suman y
la suma se corta en el doble de la más grave y en el tope de años (I-503). -/
def concursoReal (dolosas otras : List Nat) : Nat :=
  min (dolosas ++ otras).sum (min (2 * masGrave (dolosas ++ otras)) (topeAcumulacion dolosas))

theorem tope_acumulacion_entre_40_y_60 (dolosas : List Nat) :
    penaMaxima ≤ topeAcumulacion dolosas ∧ topeAcumulacion dolosas ≤ penaMaximaAcumulada := by
  have : penaMaxima ≤ penaMaximaAcumulada := by decide
  simp only [topeAcumulacion]
  split <;> omega

/-- Art. 55: tres o más delitos dolosos se acumulan "sin que la pena resultante exceda de sesenta
años". Ningún concurso pasa de ese techo. -/
theorem concurso_real_hasta_sesenta (dolosas otras : List Nat) :
    concursoReal dolosas otras ≤ penaMaximaAcumulada := by
  have := (tope_acumulacion_entre_40_y_60 dolosas).2
  simp only [concursoReal]
  omega

/-- Con menos de tres delitos dolosos el techo sigue en cuarenta años. -/
theorem concurso_real_hasta_cuarenta (dolosas otras : List Nat) (h : dolosas.length < 3) :
    concursoReal dolosas otras ≤ penaMaxima := by
  have ht : topeAcumulacion dolosas = penaMaxima := by
    simp only [topeAcumulacion]
    rw [ite_eq_right]
    omega
  simp only [concursoReal, ht]
  omega

/-- Nunca se acumula más que el doble de la pena más grave. -/
theorem concurso_real_hasta_el_doble (dolosas otras : List Nat) :
    concursoReal dolosas otras ≤ 2 * masGrave (dolosas ++ otras) := by
  simp only [concursoReal]
  omega

/-- Acumular nunca da menos que la pena más grave, si esta cabe en los cuarenta años. -/
theorem concurso_real_no_baja_de_la_mas_grave (dolosas otras : List Nat)
    (h : masGrave (dolosas ++ otras) ≤ penaMaxima) :
    masGrave (dolosas ++ otras) ≤ concursoReal dolosas otras := by
  have := masGrave_le_sum (dolosas ++ otras)
  have := (tope_acumulacion_entre_40_y_60 dolosas).1
  simp only [concursoReal]
  omega

/-- Art. 21: "Cuando varios tipos penales son subsumibles a la misma conducta, se aplicará la pena
de la infracción más grave." -/
def concursoIdeal (penas : List Nat) : Nat := masGrave penas

/-- Una sola conducta que encaja en varios tipos nunca se castiga más que varios delitos
independientes con las mismas penas. -/
theorem ideal_no_supera_real (dolosas otras : List Nat)
    (h : masGrave (dolosas ++ otras) ≤ penaMaxima) :
    concursoIdeal (dolosas ++ otras) ≤ concursoReal dolosas otras :=
  concurso_real_no_baja_de_la_mas_grave dolosas otras h

/-- Diez y tres años se suman: trece, menos que el doble de diez. -/
example : concursoReal [anios 10, anios 3] [] = anios 13 := by decide

/-- Seis delitos de un año y uno de cinco suman once años; el tope es el doble de cinco. -/
example : concursoReal [anios 5, anios 1, anios 1, anios 1, anios 1, anios 1, anios 1] [] =
    anios 10 := by decide

/-- Tres delitos dolosos de veintiséis años llegan al doble de la pena más grave, cincuenta y dos. Con
la ley anterior se cortaban en cuarenta. -/
example : concursoReal [anios 26, anios 26, anios 26] [] = anios 52 := by decide

/-- Si uno de los tres no es doloso, rige el techo de cuarenta. -/
example : concursoReal [anios 26, anios 26] [anios 26] = penaMaxima := by decide

/-! ## Arts. 39 y 43: tentativa y complicidad -/

/-- Art. 39: "la pena aplicable será de uno a dos tercios de la que le correspondería si el delito
se habría consumado." La fracción se aplica a la pena que correspondería al delito consumado
(I-504). -/
def penaTentativa (consumado : Nat) : Rango := ⟨consumado / 3, 2 * consumado / 3⟩

/-- Art. 39: "Las contravenciones solamente son punibles cuando se consuman." -/
def tentativaPunible : Infraccion → Bool
  | .delito => true
  | .contravencion => false

/-- Art. 43: "El cómplice será sancionado con una pena equivalente de un tercio a la mitad de
aquella prevista para la o el autor." -/
def penaComplice (autor : Nat) : Rango := ⟨autor / 3, autor / 2⟩

/-- Art. 43: "No cabe complicidad en las infracciones culposas." -/
def cabeComplicidad (culposa : Bool) : Bool := !culposa

theorem tentativa_bien_formada (p : Nat) : (penaTentativa p).bienFormado = true := by
  show decide (p / 3 ≤ 2 * p / 3) = true
  exact decide_eq_true (by omega)

theorem complice_bien_formado (p : Nat) : (penaComplice p).bienFormado = true := by
  show decide (p / 3 ≤ p / 2) = true
  exact decide_eq_true (by omega)

/-- La tentativa nunca llega a la pena del delito consumado. -/
theorem tentativa_menor_que_consumado (p : Nat) (h : 0 < p) : (penaTentativa p).max < p := by
  show 2 * p / 3 < p
  omega

/-- El cómplice parte del mismo mínimo que la tentativa, pero su máximo es más bajo: la mitad
contra dos tercios. -/
theorem complice_y_tentativa (p : Nat) :
    (penaComplice p).min = (penaTentativa p).min ∧ (penaComplice p).max ≤ (penaTentativa p).max := by
  show p / 3 = p / 3 ∧ p / 2 ≤ 2 * p / 3
  omega

/-! ## Arts. 44, 46 y 57: circunstancias de la infracción -/

/-- Art. 44: "Si existen al menos dos circunstancias atenuantes de la pena se impondrá el mínimo
previsto en el tipo penal, reducido en un tercio, siempre que no existan agravantes no constitutivas
o modificatorias de la infracción."

Art. 44: "Si existe al menos una circunstancia agravante no constitutivas o modificatorias de la
infracción, se impondrá la pena máxima prevista en el tipo penal, aumentada en un tercio."

Devuelve el rango dentro del cual se impone la pena. Con una agravante manda la agravante, haya o
no atenuantes; con una sola atenuante la pena queda en el rango del tipo (I-505). -/
def penaSegunCircunstancias (r : Rango) (atenuantes agravantes : Nat) : Rango :=
  if 1 ≤ agravantes then ⟨r.max + r.max / 3, r.max + r.max / 3⟩
  else if 2 ≤ atenuantes then ⟨2 * r.min / 3, 2 * r.min / 3⟩
  else r

/-- Con una agravante la pena pasa del máximo del tipo. -/
theorem agravante_supera_el_maximo (r : Rango) (a g : Nat) (hg : 1 ≤ g) :
    r.max ≤ (penaSegunCircunstancias r a g).min := by
  simp only [penaSegunCircunstancias, hg, ↓reduceIte]
  omega

/-- Con dos atenuantes y sin agravantes la pena baja del mínimo del tipo. -/
theorem atenuantes_bajo_el_minimo (r : Rango) (a : Nat) (ha : 2 ≤ a) :
    (penaSegunCircunstancias r a 0).max ≤ r.min := by
  have h0 : ¬1 ≤ 0 := by omega
  simp only [penaSegunCircunstancias, h0, ha, ↓reduceIte]
  omega

/-- Con una sola atenuante, o ninguna, y sin agravantes, rige el rango del tipo. -/
theorem una_atenuante_no_cambia_el_rango (r : Rango) (a : Nat) (ha : a ≤ 1) :
    penaSegunCircunstancias r a 0 = r := by
  have h0 : ¬1 ≤ 0 := by omega
  have h2 : ¬2 ≤ a := by omega
  simp only [penaSegunCircunstancias, h0, h2, ↓reduceIte]

/-- Las atenuantes no compensan una agravante. -/
theorem agravante_prevalece (r : Rango) (a g : Nat) (hg : 1 ≤ g) :
    penaSegunCircunstancias r a g = penaSegunCircunstancias r 0 1 := by
  simp [penaSegunCircunstancias, hg]

/-- Art. 46: a quien colabora "se le impondrá un tercio de la pena que le corresponda, siempre que
no existan agravantes no constitutivas o modificatorias de la infracción." -/
def penaAtenuanteTrascendental (corresponde agravantes : Nat) : Nat :=
  if agravantes = 0 then corresponde / 3 else corresponde

/-- Sin agravantes la colaboración deja la pena en un tercio. -/
theorem trascendental_un_tercio (p : Nat) : penaAtenuanteTrascendental p 0 = p / 3 := rfl

/-- Art. 57: "Si la persona reincide se le impondrá la pena máxima prevista en el tipo penal
incrementada en un tercio." -/
def penaReincidencia (r : Rango) : Nat := r.max + r.max / 3

/-- La reincidencia pesa lo mismo que una agravante del Art. 44. -/
theorem reincidencia_como_agravante (r : Rango) (a : Nat) :
    (penaSegunCircunstancias r a 1).min = penaReincidencia r := by
  simp [penaSegunCircunstancias, penaReincidencia]

/-! ## Arts. 140 y 144: dos rangos de ejemplo -/

/-- Art. 140: la persona que mate a otra "será sancionada con pena privativa de libertad de
veintiséis a treinta años, si concurre alguna de las siguientes circunstancias". -/
def asesinato : Rango := ⟨anios 26, anios 30⟩

/-- Art. 144: "La persona que mate a otra será sancionada con pena privativa de libertad de diez a
trece años." -/
def homicidio : Rango := ⟨anios 10, anios 13⟩

/-- El rango más alto de los tipos penales, agravado en un tercio, llega exactamente a los cuarenta
años del Art. 59: la regla de las agravantes nunca rompe el techo. -/
theorem asesinato_agravado_es_el_techo :
    (penaSegunCircunstancias asesinato 0 1).max = penaMaxima := by decide

theorem asesinato_reincidente_es_el_techo : penaReincidencia asesinato = penaMaxima := by decide

/-- El homicidio con dos atenuantes: diez años menos un tercio, 2433 días (unos seis años y
ocho meses). -/
example : penaSegunCircunstancias homicidio 2 0 = ⟨2433, 2433⟩ := by decide

/-- La tentativa de homicidio, sobre la pena máxima: de cuatro años y un tercio a ocho años y
casi ocho meses. -/
example : penaTentativa (anios 13) = ⟨1581, 3163⟩ := by decide

end LeyesEcuador.COIP
