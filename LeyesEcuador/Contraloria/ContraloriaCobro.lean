import LeyesEcuador.Contraloria.ContraloriaSanciones

/-!
# Cobro, compensación e intereses (Ley Orgánica de la Contraloría General del Estado, Arts. 31, 51, 57, 57.1, 58, 63 y 84)

Autor: Daniel Sánchez

Cuándo una resolución queda firme, quién la cobra, cuánto se retiene a un
contratista del Estado que le debe a la Contraloría y desde qué día corren los
intereses.

La retención del Art. 57.1 rige desde el 7-X-2025. La había creado la Ley Orgánica
de Integridad Pública, anulada por la sentencia 52-25-IN/25, y otra ley la volvió a
agregar cuatro días después de publicada la sentencia.

Lean prueba que la retención nunca pasa ni del pago ni de la deuda en firme, que lo
retenido más lo pagado suma lo que se debía al contratista y que una deuda impugnada
no se toca.
-/

namespace LeyesEcuador.Contraloria

/-! ## Arts. 58 y 63: cuándo queda ejecutoriada una resolución -/

/-- Art. 58: las resoluciones se entienden ejecutoriadas "cuando no hubieren sido impugnadas
por los sujetos pasivos del control, en el término previsto en el artículo 70 de esta Ley;
y, cuando hubieren sido resueltas definitivamente, según lo dispuesto en el artículo 63 de
esta Ley". Son dos caminos distintos: basta uno. -/
def resolucionEjecutoriada (vencioElTerminoParaImpugnar seImpugno resueltaDefinitivamente :
    Bool) : Bool :=
  (vencioElTerminoParaImpugnar && !seImpugno) || resueltaDefinitivamente

/-- Mientras una impugnación no se resuelve, la resolución no está ejecutoriada. -/
theorem impugnada_no_ejecutoriada (v : Bool) : resolucionEjecutoriada v true false = false := by
  cases v <;> rfl

/-- Art. 63: "Para que se inicie la recaudación o la acción coactiva será necesario que las
resoluciones de la Contraloría General del Estado se encuentren ejecutoriadas y en el caso
de haberse acudido a la Función Judicial, las sentencias de ésta también se encuentren
ejecutoriadas." -/
def puedeIniciarLaCoactiva (resolucionFirme huboJuicio sentenciaEjecutoriada : Bool) : Bool :=
  resolucionFirme && (!huboJuicio || sentenciaEjecutoriada)

example : puedeIniciarLaCoactiva true true false = false ∧
    puedeIniciarLaCoactiva true false false = true := by decide

/-- Art. 31, numeral 36: la Contraloría pide al juez medidas cautelares civiles "Una vez
ejecutoriada la resolución que establezca la responsabilidad civil culposa". -/
def puedePedirMedidasCautelares (esResponsabilidadCivilCulposa resolucionFirme : Bool) : Bool :=
  esResponsabilidadCivilCulposa && resolucionFirme

/-- Con la glosa todavía en discusión, la Contraloría no puede pedir medidas cautelares sobre
los bienes del servidor por esta vía. -/
theorem sin_firmeza_no_hay_cautelares (v : Bool) :
    puedePedirMedidasCautelares true (resolucionEjecutoriada v true false) = false := by
  cases v <;> rfl

/-! ## Arts. 51 y 57: quién cobra -/

/-- Quién cobra una obligación a favor del Estado. -/
inductive Cobrador where
  | contraloria
  | entidadAcreedora
  deriving Repr, DecidableEq

/-- Art. 57: el cobro de las resoluciones "que confirmen la existencia de responsabilidades
civiles o administrativas culposas, se ejecutará, incluso mediante procesos coactivos,
exclusivamente a través de la Contraloría General del Estado, independientemente de que la
entidad" beneficiaria tenga coactiva propia.

Art. 57: también cobra las obligaciones de entidades "que no tuvieren capacidad legal para
ejercer la coactiva, que sin derivarse del control de los recursos públicos, generen
derechos de crédito". -/
def quienCobra (naceDeUnaResolucionDeResponsabilidad entidadTieneCoactiva : Bool) : Cobrador :=
  if naceDeUnaResolucionDeResponsabilidad || !entidadTieneCoactiva then .contraloria
  else .entidadAcreedora

/-- Para lo que nace de una resolución de responsabilidad, la coactiva propia de la entidad
no cambia nada. -/
theorem resoluciones_las_cobra_la_contraloria (e : Bool) : quienCobra true e = .contraloria := by
  cases e <;> rfl

/-- Los Arts. 51 y 57 nombran a cobradores distintos para la misma multa administrativa: el
51, a la propia entidad por retención; el 57, solo a la Contraloría. El texto del 57 es de
2017 y el del 51 no se reformó; el modelo aplica el 57 (I-2813). -/
theorem multa_con_dos_cobradores :
    recaudadorSegunArt51 true = .laEntidadALaQuePertenece ∧ quienCobra true true = .contraloria := by
  decide

/-! ## Art. 31, numeral 33: títulos incobrables -/

/-- Art. 31, numeral 33: se da de baja un título de crédito "siempre y cuando se demuestre
que se hubieren hecho incobrables y cuya cuantía, incluidos los intereses, no supere los
cuarenta dólares". -/
def puedeDarseDeBajaPorIncobrable (demostradoIncobrable : Bool) (capital intereses : Centavos) :
    Bool :=
  demostradoIncobrable && decide (capital + intereses ≤ usd 40)

example : puedeDarseDeBajaPorIncobrable true (usd 35) (usd 5) = true ∧
    puedeDarseDeBajaPorIncobrable true (usd 35) (usd 6) = false := by decide

/-- La multa administrativa más baja de 2026 no se puede dar de baja por incobrable: pasa de
cuarenta dólares sin contar intereses. -/
theorem multa_de_2026_no_se_da_de_baja (multa intereses : Nat) (b : Bool)
    (h : multaAdministrativaValida 2026 multa = true) :
    puedeDarseDeBajaPorIncobrable b multa intereses = false := by
  have h1 : 1 * 48200 ≤ multa ∧ multa ≤ 20 * 48200 := of_decide_eq_true h
  have : ¬ (multa + intereses ≤ usd 40) := by
    show ¬ (multa + intereses ≤ 4000)
    omega
  simp [puedeDarseDeBajaPorIncobrable, this]

/-! ## Art. 57.1: retención al contratista que debe -/

/-- Una obligación del contratista con la Contraloría. -/
structure ObligacionDelContratista where
  monto : Nat
  /-- La responsabilidad está en firme. -/
  enFirme : Bool
  /-- Está impugnada en sede administrativa o judicial. -/
  impugnada : Bool
  deriving Repr, DecidableEq

/-- Art. 57.1: se retienen los "valores pendientes en firme con la Contraloría General del
Estado". Si las obligaciones "se encuentren impugnados en sede administrativa o judicial, no
se podrá aplicar esta retención". Suma de lo que se puede retener. -/
def deudaRetenible : List ObligacionDelContratista → Nat
  | [] => 0
  | o :: os => (if o.enFirme && !o.impugnada then o.monto else 0) + deudaRetenible os

/-- Art. 57.1: "la entidad contratante deberá retener automáticamente, del monto a pagar, el
valor correspondiente a dichas obligaciones". Si la deuda pasa del pago, se retiene el pago
entero (I-2816). -/
def retencion (montoAPagar : Nat) (obligaciones : List ObligacionDelContratista) : Nat :=
  min montoAPagar (deudaRetenible obligaciones)

/-- Lo que recibe el contratista. -/
def netoParaElContratista (montoAPagar : Nat) (obligaciones : List ObligacionDelContratista) :
    Nat :=
  montoAPagar - retencion montoAPagar obligaciones

/-- La retención no pasa del pago ni de la deuda en firme, y con el neto suma el pago. -/
theorem retencion_acotada (p : Nat) (os : List ObligacionDelContratista) :
    retencion p os ≤ p ∧ retencion p os ≤ deudaRetenible os ∧
      retencion p os + netoParaElContratista p os = p := by
  simp only [netoParaElContratista, retencion]
  omega

/-- Impugnar una obligación la saca de la cuenta: con todas impugnadas, el contratista cobra
el pago completo. -/
theorem todo_impugnado_se_paga_completo (p : Nat) (os : List ObligacionDelContratista)
    (h : ∀ o ∈ os, o.impugnada = true) : netoParaElContratista p os = p := by
  have hd : deudaRetenible os = 0 := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      have ho := h o (by simp)
      simp [deudaRetenible, ho, ih (fun x hx => h x (by simp [hx]))]
  simp [netoParaElContratista, retencion, hd]

/-- Un pago de 10.000 con una deuda firme de 3.000 y una impugnada de 4.000: se retienen
3.000. -/
example : retencion 10000 [⟨3000, true, false⟩, ⟨4000, true, true⟩] = 3000 ∧
    netoParaElContratista 10000 [⟨3000, true, false⟩, ⟨4000, true, true⟩] = 7000 := by decide

/-- Art. 57.1: la retención "extinguirá parcialmente o totalmente, según corresponda, la
deuda" y la Contraloría da de baja las obligaciones "siempre y cuando hayan sido cubiertas en
su totalidad". Se dan de baja todas las obligaciones de la lista: están en firme, ninguna está
impugnada y la retención las cubre completas. -/
def seDaDeBaja (montoAPagar : Nat) (obligaciones : List ObligacionDelContratista) : Bool :=
  obligaciones.all (fun o => o.enFirme && !o.impugnada) &&
    decide (0 < deudaRetenible obligaciones) &&
    decide (retencion montoAPagar obligaciones = deudaRetenible obligaciones)

/-- Las obligaciones en firme y sin impugnar se dan de baja justo cuando el pago alcanza a
cubrirlas. -/
theorem baja_si_el_pago_alcanza (p : Nat) (os : List ObligacionDelContratista)
    (h : ∀ o ∈ os, o.enFirme = true ∧ o.impugnada = false) :
    seDaDeBaja p os = true ↔ 0 < deudaRetenible os ∧ deudaRetenible os ≤ p := by
  have ha : os.all (fun o => o.enFirme && !o.impugnada) = true := by
    simp only [List.all_eq_true]
    intro o ho
    simp [h o ho]
  have e : seDaDeBaja p os = true ↔
      0 < deudaRetenible os ∧ min p (deudaRetenible os) = deudaRetenible os := by
    simp only [seDaDeBaja, retencion, ha, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr Iff.rfl decide_eq_true_iff
  rw [e]
  omega

/-- Una deuda firme de 3.000 se da de baja con un pago de 10.000. Una impugnada de 4.000 no: de ella
no se retuvo nada. -/
example : seDaDeBaja 10000 [⟨3000, true, false⟩] = true ∧
    seDaDeBaja 10000 [⟨4000, true, true⟩] = false ∧
    seDaDeBaja 10000 [⟨3000, true, false⟩, ⟨4000, true, true⟩] = false := by decide

/-! ## Art. 84: desde cuándo corren los intereses -/

/-- De dónde nace la deuda, con los días que importan para el interés. -/
inductive OrigenDeLaDeuda where
  /-- Numeral 1. -/
  | resolucionConfirmatoria (diaDelPerjuicio : Nat)
  /-- Numeral 2. -/
  | delito (diaDeLaInfraccion : Nat)
  /-- Numeral 3. -/
  | faltanteCubiertoDuranteElExamen (diaDelFaltante : Nat)
  /-- Numeral 4. -/
  | pagoIndebido (diaDelDesembolso : Nat)
  /-- Numeral 5. -/
  | multa (diaDeLaFalta diaDeLaNotificacion : Nat)
  deriving Repr, DecidableEq

/-- Art. 84: los intereses corren en las resoluciones confirmatorias "desde la fecha en que se
ocasionó el perjuicio"; en delitos, "desde la fecha real o presunta en que se produjere la
infracción"; en faltantes, "desde la fecha real o presunta en que se produjere el mismo"; en
pago indebido, "desde la fecha del desembolso hasta la recuperación del monto
correspondiente"; "En las multas, desde la fecha de notificación hasta la fecha de pago". -/
def inicioDelInteres : OrigenDeLaDeuda → Nat
  | .resolucionConfirmatoria d => d
  | .delito d => d
  | .faltanteCubiertoDuranteElExamen d => d
  | .pagoIndebido d => d
  | .multa _ notificacion => notificacion

/-- Días que generan interés hasta que se paga. -/
def diasDeInteres (o : OrigenDeLaDeuda) (diaDelPago : Nat) : Nat :=
  diaDelPago - inicioDelInteres o

/-- Por el mismo hecho, la multa genera interés menos días que el perjuicio: el perjuicio
cuenta desde que ocurrió y la multa desde que se notificó. -/
theorem multa_genera_menos_interes (hecho notificacion pago : Nat) (h : hecho ≤ notificacion) :
    diasDeInteres (.multa hecho notificacion) pago ≤
      diasDeInteres (.resolucionConfirmatoria hecho) pago := by
  simp only [diasDeInteres, inicioDelInteres]
  omega

/-- Un perjuicio del día 0, notificado el día 1.000 y pagado el 1.100. -/
example : diasDeInteres (.multa 0 1000) 1100 = 100 ∧
    diasDeInteres (.resolucionConfirmatoria 0) 1100 = 1100 := by decide

end LeyesEcuador.Contraloria
