import LeyesEcuador.Basico

/-!
# Aranceles, tasas y defensa comercial (COPCI, Arts. 76 a 80, 87, 89 y 90)

Autor: Daniel Sánchez

Los montos están en centavos.
-/

namespace LeyesEcuador.COPCI

/-! ## Arts. 76 y 77: aranceles -/

inductive Arancel where
  | adValorem (porciento : Nat)
  | especifico (porUnidad : Nat)
  | mixto (porciento porUnidad : Nat)
  deriving Repr, DecidableEq

/-- Art. 76: las tarifas se expresan en "términos porcentuales del valor en aduana de la mercancía
(ad-valórem), en términos monetarios por unidad de medida (específicos), o como una combinación de
ambos (mixtos)." -/
def derechoArancelario (a : Arancel) (valorEnAduana unidades : Nat) : Nat :=
  match a with
  | .adValorem p => porcentaje p valorEnAduana
  | .especifico u => u * unidades
  | .mixto p u => porcentaje p valorEnAduana + u * unidades

example : derechoArancelario (.mixto 10 (usd 2)) (usd 1000) 50 = usd 200 := by decide

/-- Art. 77, letra b): en el contingente hay "un nivel arancelario para cierta cantidad o valor de
mercancías importadas o exportadas, y una tarifa diferente" para lo que excede. Por cantidad. -/
def arancelContingente (cupo tarifaDentro tarifaFuera cantidad : Nat) : Nat :=
  tarifaDentro * min cupo cantidad + tarifaFuera * (cantidad - cupo)

/-- Sin pasar del cupo, todo paga la tarifa de dentro. -/
theorem dentro_del_cupo (c d f q : Nat) (h : q ≤ c) : arancelContingente c d f q = d * q := by
  simp [arancelContingente, Nat.min_eq_right h, Nat.sub_eq_zero_of_le h]

/-! ## Arts. 78 y 79: medidas no arancelarias -/

inductive Flujo where
  | importacion
  | exportacion
  deriving Repr, DecidableEq

inductive Motivo where
  /-- Art. 78, letras a) a h). -/
  | derechoFundamental
  | tratados
  | vidaSaludYSeguridad
  | ambiente
  | respuestaARestricciones
  | balanzaDePagos
  | traficoIlicito
  | observanciaDeLeyes
  /-- Art. 79, letras a) a c). -/
  | escasezOPrecios
  | recursosYPatrimonio
  | conveniencia
  deriving Repr, DecidableEq

/-- Art. 78: el Comité puede regular "a la importación y exportación de mercancías" por los
motivos de sus letras. Art. 79 agrega otros solo "a la exportación", como "Para evitar escasez de
productos alimenticios". -/
def motivoAplicable (m : Motivo) (f : Flujo) : Bool :=
  match m with
  | .escasezOPrecios | .recursosYPatrimonio | .conveniencia => f == .exportacion
  | _ => true

theorem escasez_no_frena_importaciones : motivoAplicable .escasezOPrecios .importacion = false := by
  decide

/-! ## Art. 80: tasas -/

/-- Art. 80: las tasas "se fijarán en proporción al costo de los servicios efectivamente prestados"
y solo se exigen desde su aprobación por el órgano rector "publicado en el Registro Oficial". Se
toma que la tasa no puede pasar del costo (I-3616). -/
def tasaExigible (aprobada publicada : Bool) (tasa costo : Nat) : Bool :=
  aprobada && publicada && decide (tasa ≤ costo)

/-! ## Art. 87: dudas sobre el origen -/

/-- Art. 87: con dudas sobre el origen, la aduana "podrá aceptar la constitución de una garantía
por el valor de los aranceles, derechos y tributos correspondientes". -/
def garantiaPorOrigen (aranceles derechos tributos : Nat) : Nat := aranceles + derechos + tributos

/-! ## Arts. 89 y 90: defensa comercial -/

/-- Art. 89: los derechos antidumping y compensatorios "se eliminarán en un plazo de cinco años,
contados a partir de su entrada en vigor". No prevé prórroga aquí (I-3617). `anios` son los años
cumplidos desde la entrada en vigor. -/
def antidumpingVigente (anios : Nat) : Bool := decide (anios < 5)

/-- Art. 89: las salvaguardias "tendrán vigencia hasta por cuatro años y podrán ser prorrogadas
hasta por cuatro años más, siempre que se justifique la necesidad de su mantenimiento". -/
def salvaguardiaValida (inicial prorroga : Nat) (justificada : Bool) : Bool :=
  decide (inicial ≤ 4) && (prorroga == 0 || (justificada && decide (prorroga ≤ 4)))

theorem salvaguardia_hasta_ocho (i p : Nat) (j : Bool) (h : salvaguardiaValida i p j = true) :
    i + p ≤ 8 := by
  simp only [salvaguardiaValida, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  omega

/-- Art. 89: el gravamen puede ser menor al margen "siempre y cuando sean suficientes para
desalentar la importación de productos". -/
def gravamenAdmisible (gravamen margen : Nat) (desalienta : Bool) : Bool :=
  decide (gravamen ≤ margen) && (gravamen == margen || desalienta)

/-- Art. 90: lo cobrado por medidas provisionales "se devolverán si al término de la
investigación no se determina que el aumento de las importaciones ha causado o ha amenazado causar
un daño grave". El mismo criterio se usa para el antidumping (I-3618). -/
def devolucionProvisional (seDeterminaDano : Bool) (cobrado : Nat) : Nat :=
  if seDeterminaDano then 0 else cobrado

end LeyesEcuador.COPCI
