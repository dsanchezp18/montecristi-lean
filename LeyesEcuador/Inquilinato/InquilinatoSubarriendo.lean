import LeyesEcuador.Inquilinato.InquilinatoTerminacion

/-!
# Subarriendo y cesión (Ley de Inquilinato, Arts. 36, 39 y 40)

Autor: Daniel Sánchez

Art. 36:

> El canon del subarrendamiento total no podrá exceder el canon del contrato
> principal.

La reforma del R.O.-7S. 433, 21-XII-2026, reescribió los tres artículos. Lean prueba que nadie
gana subarrendando un inmueble entero, que subarrendarlo por partes tampoco da más que el canon
principal y que el subarriendo sin permiso escrito es siempre causal de terminación.
-/

namespace LeyesEcuador.Inquilinato

open COGEP (Calendario enTermino semanaHabil)

/-! ## Art. 36: límites del subarriendo -/

/-- Autorización del arrendador. -/
structure Autorizacion where
  previa : Bool
  expresa : Bool
  escrita : Bool
  deriving Repr, DecidableEq

/-- Art. 36: no se puede ceder ni subarrendar "sin autorización previa, expresa y escrita del
arrendador, que podrá constar en soporte físico o electrónico". -/
def Autorizacion.vale (a : Autorizacion) : Bool := a.previa && a.expresa && a.escrita

/-- Un subarriendo. `parte` de `total` es el peso de lo subarrendado en el inmueble. -/
structure Subarriendo where
  autorizacion : Autorizacion
  /-- Quien subarrienda es a su vez subarrendatario o cesionario. -/
  esDeSegundoGrado : Bool
  meses : Nat
  canon : Nat
  parte : Nat
  total : Nat
  deriving Repr, DecidableEq

/-- Art. 36: canon máximo del subarriendo. Si es total, el del contrato principal; si es de una
parte, "el canon deberá guardar proporción con la superficie, condiciones y prestaciones
correspondientes a la parte subarrendada". El peso de cada parte es un dato (I-3307). -/
def canonMaximoDelSubarriendo (canonPrincipal parte total : Nat) : Nat :=
  canonPrincipal * parte / total

/-- Art. 36: "El subarrendamiento o cesión no podrá celebrarse por un plazo superior al que reste
del contrato principal", y "El subarrendatario no podrá subarrendar nuevamente, total o
parcialmente, el inmueble". -/
def subarriendoValido (s : Subarriendo) (canonPrincipal mesesQueRestan : Nat) : Bool :=
  s.autorizacion.vale && !s.esDeSegundoGrado && decide (s.meses ≤ mesesQueRestan) &&
    decide (0 < s.total) && decide (s.parte ≤ s.total) &&
    decide (s.canon ≤ canonMaximoDelSubarriendo canonPrincipal s.parte s.total)

/-- Un subarriendo válido, total o parcial, nunca cobra más que el canon principal. -/
theorem subarriendo_no_pasa_del_principal {s : Subarriendo} {c m : Nat}
    (h : subarriendoValido s c m = true) : s.canon ≤ c := by
  simp only [subarriendoValido, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, ht⟩, hp⟩, hc⟩ := h
  refine Nat.le_trans hc ?_
  unfold canonMaximoDelSubarriendo
  rw [Nat.div_le_iff_le_mul_add_pred ht]
  have : c * s.parte ≤ c * s.total := Nat.mul_le_mul_left c hp
  rw [Nat.mul_comm s.total c]
  omega

/-- Subarrendar un inmueble cuarto por cuarto tampoco deja ganancia: los cánones máximos de las
partes, sumados, no pasan del canon principal. -/
theorem por_partes_tampoco (canonPrincipal : Nat) (partes : List Nat) :
    (partes.map (fun p => canonMaximoDelSubarriendo canonPrincipal p partes.sum)).sum ≤
      canonPrincipal :=
  repartir_sum_le canonPrincipal partes

/-- Art. 36: el canon de una parte tampoco puede "superar indirectamente el límite máximo previsto en
el artículo 17 de esta Ley". Si el canon principal respeta el tope del inmueble, el subarriendo de
una parte respeta el tope de esa parte. -/
theorem subarriendo_dentro_del_tope {canonPrincipal tope : Nat} (h : canonPrincipal ≤ tope)
    (parte total : Nat) : canonMaximoDelSubarriendo canonPrincipal parte total ≤
      canonMaximoDelSubarriendo tope parte total :=
  Nat.div_le_div_right (Nat.mul_le_mul_right parte h)

/-- Canon principal de US$ 400 y un cuarto que pesa la cuarta parte: hasta US$ 100. -/
example : subarriendoValido ⟨⟨true, true, true⟩, false, 6, usd 100, 1, 4⟩ (usd 400) 12 = true ∧
    subarriendoValido ⟨⟨true, true, true⟩, false, 6, usd 100 + 1, 1, 4⟩ (usd 400) 12 = false ∧
    subarriendoValido ⟨⟨true, true, true⟩, false, 13, usd 100, 1, 4⟩ (usd 400) 12 = false := by
  decide

/-- Art. 36: el subarriendo o la cesión sin esa autorización "constituirán causal de terminación
del contrato de arrendamiento". Es la causal f) del Art. 30, que solo nombra la autorización
escrita; desde la reforma vale además la que no fue previa o expresa (I-3320). -/
def subarriendoEsCausal (a : Autorizacion) : Bool := !a.vale

/-- Todo lo que era causal por el Art. 30, letra f), lo es por el Art. 36. -/
theorem sin_escrito_siempre_es_causal (a : Autorizacion)
    (h : causalProcede (.subarriendo a.escrita) = true) : subarriendoEsCausal a = true := by
  cases a with
  | mk p e s => cases s <;> simp_all [causalProcede, subarriendoEsCausal, Autorizacion.vale]

/-- Un permiso escrito dado después de subarrendar no cumple el Art. 36. -/
example : causalProcede (.subarriendo true) = false ∧
    subarriendoEsCausal ⟨false, true, true⟩ = true := by decide

/-! ## Art. 39: subarriendo no autorizado -/

/-- Art. 39: terminado el contrato principal, el subarrendatario no autorizado tiene desde la
notificación "un plazo de treinta días para restituir el inmueble, siempre que durante ese
período pague al arrendador el canon que proporcionalmente corresponda y cumpla las demás
obligaciones derivadas del uso del inmueble". -/
def puedeSeguirOcupando (paga cumple : Bool) (notificacion hoy : Nat) : Bool :=
  paga && cumple && decide (hoy ≤ notificacion + 30)

example : puedeSeguirOcupando true true 0 30 = true ∧ puedeSeguirOcupando true true 0 31 = false ∧
    puedeSeguirOcupando false true 0 5 = false := by decide

/-- Art. 39: el subarrendatario engañado recibe "una indemnización mínima equivalente a tres meses
del canon de subarrendamiento, sin perjuicio de reclamar los daños adicionales que pueda
acreditar". Los daños adicionales son los que el mínimo no cubre. -/
def indemnizacionDelSubarrendatario (canonDeSubarriendo danosAdicionales : Nat) : Nat :=
  3 * canonDeSubarriendo + danosAdicionales

/-- Subarrendar sin permiso cuesta tres cánones aunque no se pruebe ningún daño. -/
theorem minimo_sin_probar_danos (c d : Nat) :
    indemnizacionDelSubarrendatario c 0 = 3 * c ∧ 3 * c ≤ indemnizacionDelSubarrendatario c d := by
  unfold indemnizacionDelSubarrendatario
  omega

/-! ## Art. 40: continuación del subarrendatario autorizado -/

/-- Por qué terminó el contrato principal. -/
inductive FinDelPrincipal where
  | culpaExclusivaDelArrendatario
  | abandonoVoluntario
  | otraCausa
  deriving Repr, DecidableEq

/-- Art. 40: si el contrato principal termina "por una causa exclusivamente imputable al
arrendatario o por abandono voluntario del inmueble", el subarrendatario autorizado sigue como
arrendatario directo "siempre que se encuentre al día en las obligaciones que le sean aplicables
y manifieste al arrendador su voluntad de continuar en el inmueble dentro del término de diez
días contado desde la notificación de la terminación del contrato principal". -/
def continuaComoArrendatario (cal : Calendario) (fin : FinDelPrincipal) (a : Autorizacion)
    (alDia : Bool) (notificacion : Nat) (manifestacion : Option Nat) : Bool :=
  decide (fin ≠ .otraCausa) && a.vale && alDia &&
    manifestacion.any (fun dia => enTermino cal 10 notificacion dia)

/-- Quien lo dice el mismo día de la notificación conserva el derecho. -/
example : continuaComoArrendatario (semanaHabil []) .abandonoVoluntario ⟨true, true, true⟩ true 0
    (some 0) = true := by decide

/-- Notificado un lunes, puede decirlo hasta el lunes de la tercera semana. -/
example : continuaComoArrendatario (semanaHabil []) .abandonoVoluntario ⟨true, true, true⟩ true 0
      (some 14) = true ∧
    continuaComoArrendatario (semanaHabil []) .abandonoVoluntario ⟨true, true, true⟩ true 0
      (some 15) = false ∧
    continuaComoArrendatario (semanaHabil []) .otraCausa ⟨true, true, true⟩ true 0 (some 3) =
      false := by decide

/-- Nadie que subarrendó sin permiso pasa a ser arrendatario directo. -/
theorem sin_autorizacion_no_continua (cal : Calendario) (f : FinDelPrincipal) (a : Autorizacion)
    (alDia : Bool) (n : Nat) (m : Option Nat) (h : subarriendoEsCausal a = true) :
    continuaComoArrendatario cal f a alDia n m = false := by
  simp only [subarriendoEsCausal, Bool.not_eq_true'] at h
  simp [continuaComoArrendatario, h]

/-- Art. 40: el canon lo acuerdan las partes hasta el máximo del Art. 17. "A falta de acuerdo, se
mantendrá provisionalmente el canon que corresponda a la relación previa"; si el subarriendo era
de una parte, "se aplicará el valor proporcional correspondiente". -/
def canonAlContinuar (acordado : Option Nat) (canonPrevio parte total tope : Nat) : Nat :=
  min tope (acordado.getD (canonMaximoDelSubarriendo canonPrevio parte total))

/-- Con acuerdo o sin él, el nuevo canon respeta el máximo. -/
theorem continuar_dentro_del_tope (a : Option Nat) (c p t tope : Nat) :
    canonAlContinuar a c p t tope ≤ tope := Nat.min_le_left _ _

/-- Art. 40: continuar "no implicará que el subarrendatario o cesionario asuma las obligaciones
pendientes del arrendatario principal, salvo aquellas que le sean directamente imputables". Deuda
que se le puede cobrar. -/
def deudaQueAsume (_pendienteDelArrendatario imputableAlSubarrendatario : Nat) : Nat :=
  imputableAlSubarrendatario

example : deudaQueAsume (usd 1200) 0 = 0 := by decide

end LeyesEcuador.Inquilinato
