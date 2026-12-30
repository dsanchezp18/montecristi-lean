import LeyesEcuador.Basico

/-!
# El salario digno y su compensación económica (COPCI, Arts. 8 a 10)

Autor: Daniel Sánchez

Los montos están en centavos. El costo de la canasta y el número de perceptores del hogar los
fija cada año el organismo de estadísticas y son datos. El Art. 10 remite al artículo nueve para
el umbral de los trabajadores con derecho (I-3600).
-/

namespace LeyesEcuador.COPCI

/-! ## Art. 8: cuánto es el salario digno -/

/-- Art. 8: el salario digno "corresponde al costo de la canasta básica familiar dividido para el
número de perceptores del hogar". El número de perceptores puede no ser entero: se da en
centésimas, así 1,60 es 160. -/
def salarioDigno (canasta perceptoresCentesimas : Nat) : Nat :=
  canasta * 100 / perceptoresCentesimas

/-- Una canasta de US$ 800 con 1,60 perceptores da un salario digno de US$ 500. -/
example : salarioDigno (usd 800) 160 = usd 500 := by decide

/-- Con al menos un perceptor, el salario digno no pasa del costo de la canasta. -/
theorem salarioDigno_le_canasta (canasta p : Nat) (h : 100 ≤ p) :
    salarioDigno canasta p ≤ canasta := by
  unfold salarioDigno
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_left canasta h)

/-! ## Art. 9: qué se suma para saber si se lo recibe -/

/-- Lo que recibió un trabajador. El sueldo, las comisiones y los beneficios son mensuales; las
décimas, las utilidades y los fondos de reserva son los del año. `mesesTrabajados` va de 1 a 12. -/
structure Ingresos where
  sueldoMensual : Nat
  decimoTercero : Nat
  decimoCuarto : Nat
  comisiones : Nat
  utilidades : Nat
  beneficiosAdicionales : Nat
  fondosDeReserva : Nat
  mesesTrabajados : Nat
  deriving Repr, DecidableEq

/-- Art. 9: se suman "El sueldo o salario mensual", "La decimotercera remuneración dividida para
doce", "La decimocuarta remuneración dividida para doce", las comisiones, las utilidades
"divididas para doce", los beneficios adicionales y "Los fondos de reserva". La letra g) no dice
que se dividan para doce; se dividen, como los demás valores anuales (I-3601). Con menos de un año,
"el cálculo será proporcional al tiempo de trabajo": se divide para los meses trabajados (I-4603).
-/
def componentesMensuales (i : Ingresos) : Nat :=
  i.sueldoMensual + i.decimoTercero / i.mesesTrabajados + i.decimoCuarto / i.mesesTrabajados
    + i.comisiones + i.utilidades / i.mesesTrabajados + i.beneficiosAdicionales
    + i.fondosDeReserva / i.mesesTrabajados

/-- Art. 9: se cumple si la suma alcanza el salario digno del Art. 8. -/
def recibeSalarioDigno (digno : Nat) (i : Ingresos) : Bool := decide (digno ≤ componentesMensuales i)

/-- Quien ya gana el salario digno como sueldo lo recibe. -/
theorem sueldo_basta (digno : Nat) (i : Ingresos) (h : digno ≤ i.sueldoMensual) :
    recibeSalarioDigno digno i = true := by
  refine decide_eq_true ?_
  unfold componentesMensuales
  simp only [Nat.add_assoc]
  exact Nat.le_trans h (Nat.le_add_right _ _)

example : recibeSalarioDigno (usd 500)
    ⟨usd 470, usd 470, usd 470, 0, 0, 0, 0, 12⟩ = true := by decide

/-! ## Art. 10: la compensación económica -/

/-- Datos del empleador en el ejercicio. -/
structure Empleador where
  esSociedadOContabilidad : Bool
  utilidadDelEjercicio : Nat
  anticipoDeRenta : Nat
  deriving Repr, DecidableEq

/-- Art. 10: es obligatoria para quienes "Sean Sociedades o Personas Naturales obligadas a llevar
contabilidad", "tuvieren utilidades del ejercicio" y "hayan pagado un anticipo al impuesto a la
Renta inferior a la utilidad". El anticipo ya no existe como antes en la LRTI (I-3602). -/
def obligadoACompensar (e : Empleador) : Bool :=
  e.esSociedadOContabilidad && decide (0 < e.utilidadDelEjercicio)
    && decide (e.anticipoDeRenta < e.utilidadDelEjercicio)

/-- Lo que le falta a cada trabajador para llegar al salario digno en los meses que trabajó en el
año. Los que ya lo reciben tienen déficit cero. -/
def deficitAnual (digno : Nat) (i : Ingresos) : Nat :=
  (digno - componentesMensuales i) * i.mesesTrabajados

example : deficitAnual (usd 500) ⟨usd 400, 0, 0, 0, 0, 0, 0, 6⟩ = usd 600 := by decide

/-- Art. 10: el empleador destina "un porcentaje equivalente de hasta el 100% de las utilidades
del ejercicio, de ser necesario"; si no alcanza, "esta se repartirá entre dichos trabajadores, de
manera proporcional a la diferencia existente". Si alcanza, cada uno recibe su déficit. -/
def compensacion (e : Empleador) (deficits : List Nat) : List Nat :=
  if !obligadoACompensar e then deficits.map (fun _ => 0)
  else if deficits.sum ≤ e.utilidadDelEjercicio then deficits
  else repartir e.utilidadDelEjercicio deficits

/-- La compensación total no pasa de las utilidades del ejercicio. -/
theorem compensacion_no_pasa_de_utilidades (e : Empleador) (d : List Nat) :
    (compensacion e d).sum ≤ e.utilidadDelEjercicio := by
  unfold compensacion
  split
  · have h : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [h]
    exact Nat.zero_le _
  · split
    · assumption
    · exact repartir_sum_le _ _

/-- Art. 10: "se podrá distribuir hasta el mes de marzo del año siguiente". -/
def compensacionOportuna (ejercicio anioDePago mesDePago : Nat) : Bool :=
  decide (anioDePago = ejercicio) || (decide (anioDePago = ejercicio + 1) && decide (mesDePago ≤ 3))

/-- Dos trabajadores a los que les faltan US$ 600 y US$ 1.200 al año, y utilidades de
US$ 900: reciben US$ 300 y US$ 600. -/
example : compensacion ⟨true, usd 900, 0⟩ [usd 600, usd 1200] = [usd 300, usd 600] := by decide

end LeyesEcuador.COPCI
