import LeyesEcuador.COIP.COIPAduanaEconomia
import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Infracciones aduaneras y sus sanciones (COPCI, Arts. 175, 176, 190 a 194 y 200)

Autor: Daniel Sánchez

Las medidas preventivas, las contravenciones y faltas reglamentarias con sus multas, la clausura
por no entregar información y la prescripción. Las multas van en centavos y reciben el salario
básico unificado.

Lean prueba que la frontera entre la contravención del Art. 190 y el delito del COIP (Arts. 299 a
302) no deja huecos ni solapamientos: con la misma cuantía es una cosa o la otra.
-/

namespace LeyesEcuador.COPCI

open CodigoTributario (Fecha sumarAnios)

/-! ## Art. 175: mercancía no apta para el consumo -/

inductive QuienPaga where
  | responsableDeLaMercancia
  | aduana
  deriving Repr, DecidableEq

/-- Art. 175: la mercancía no apta para el consumo humano se destruye de inmediato "a costo del
propietario, consignante, tenedor o declarante de ser este identificado y localizable, de otra
forma, será pagado por el Servicio Nacional de Aduana del Ecuador". -/
def costoDeDestruccion (identificado localizable : Bool) : QuienPaga :=
  if identificado && localizable then .responsableDeLaMercancia else .aduana

/-! ## Art. 176: medidas preventivas -/

inductive Medida where
  | inmovilizacion
  | retencionProvisional
  | aprehension
  deriving Repr, DecidableEq

/-- Art. 176: "La inmovilización no podrá durar más de tres días hábiles", "La retención no podrá
durar más de tres días hábiles" y "La aprehensión no podrá durar más de tres días". -/
def diasMaximos (_ : Medida) : Nat := 3

/-- Art. 176: en la aprehensión la ley no dice que los días sean hábiles; se leen como de
calendario (I-3704). -/
def enDiasHabiles : Medida → Bool
  | .aprehension => false
  | _ => true

/-- Se entiende vigente la medida si los días que cuentan no pasan de tres. -/
def medidaVigente (m : Medida) (diasHabiles diasCorridos : Nat) : Bool :=
  decide ((if enDiasHabiles m then diasHabiles else diasCorridos) ≤ diasMaximos m)

/-- Cinco días corridos con un fin de semana: la inmovilización sigue vigente y la aprehensión
venció. -/
example : medidaVigente .inmovilizacion 3 5 = true ∧ medidaVigente .aprehension 3 5 = false := by
  decide

/-! ## Arts. 190 y 191: contravenciones -/

/-- Las contravenciones del Art. 190. La letra k) está derogada. -/
inductive Contravencion where
  | a | b | c | d | e | f | g | h | i | j | l | m | n | o | p
  deriving Repr, DecidableEq

/-- Art. 190, letra n): receptación, defraudación y mal uso de exenciones sobre mercancías "cuya
cuantía sea igual o inferior a ciento cincuenta salarios básicos unificados del trabajador en
general". -/
def esContravencionN (cuantia sbu : Centavos) : Bool := decide (cuantia ≤ 150 * sbu)

/-- Art. 190, letra o): el contrabando sobre mercancías "cuya cuantía sea inferior a diez
salarios básicos unificados del trabajador en general". -/
def esContravencionO (cuantia sbu : Centavos) : Bool := decide (cuantia < 10 * sbu)

/-- Con cada cuantía, la defraudación es contravención (Art. 190 n) o delito (COIP, Art. 299),
nunca ambas ni ninguna. -/
theorem defraudacion_o_contravencion (cuantia tributos sbu : Nat) (servidor : Bool) :
    (COIP.defraudacionAduanera cuantia tributos sbu servidor).isSome =
      !esContravencionN cuantia sbu := by
  unfold COIP.defraudacionAduanera esContravencionN
  split <;> simp_all <;> omega

theorem receptacion_o_contravencion (cuantia valor sbu : Nat) :
    (COIP.receptacionAduanera cuantia valor sbu).isSome = !esContravencionN cuantia sbu := by
  unfold COIP.receptacionAduanera esContravencionN
  split <;> simp_all <;> omega

theorem mal_uso_o_contravencion (cuantia sbu : Nat) (adquirente : Bool) :
    (COIP.malUsoExenciones cuantia sbu adquirente).isSome = !esContravencionN cuantia sbu := by
  unfold COIP.malUsoExenciones esContravencionN
  split <;> simp_all <;> omega

/-- Art. 190 o) con el Art. 301 del COIP: el contrabando de diez salarios o más es delito. -/
theorem contrabando_o_contravencion (cuantia valor sbu : Nat) :
    (COIP.contrabando cuantia valor sbu).isSome = !esContravencionO cuantia sbu := by
  unfold COIP.contrabando esContravencionO
  split <;> simp_all <;> omega

/-- Art. 190, letra p): "Comercializar mercancías con un precio de venta al público menor al
valor correspondiente al pago de impuestos y aranceles", salvo crisis económica "pública y
notoria, liquidaciones de inventario o caducidad inminente". -/
def esContravencionP (precio impuestosYAranceles : Centavos)
    (crisisLiquidacionOCaducidad : Bool) : Bool :=
  decide (precio < impuestosYAranceles) && !crisisLiquidacionOCaducidad

/-- Lo que la multa de cada letra necesita saber. -/
structure Datos where
  sbu : Nat
  valorEnAduana : Nat
  /-- Días de retraso hasta el abandono definitivo, si lo hubo. -/
  diasDeRetraso : Nat
  /-- Para n) y o): la multa que fija el tipo penal para el caso. -/
  multaPenal : Nat
  deriving Repr, DecidableEq

/-- Art. 191: letra a), "multa equivalente a un (1) salario básico unificado"; letras b) a e),
"cinco (5) salarios básicos unificados"; letras f), g), h), l) y m), "diez (10) salarios básicos
unificados"; letra i), "diez por ciento (10%) del valor en aduana de la mercancía"; letra j), "1
salario básico unificado por cada día de retraso, hasta que opere el abandono definitivo. En
ningún caso, la sanción podrá ser superior al valor en aduana de las mercancías." Ese tope se lee
solo para la letra j) (I-3705). Letras n) y o), "setenta por ciento de la multa establecida para
cada tipo penal" (I-3706); letra p), "una multa de cinco (5) veces el valor en aduana de la
mercancía". -/
def multa (d : Datos) : Contravencion → Nat
  | .a => d.sbu
  | .b | .c | .d | .e => 5 * d.sbu
  | .f | .g | .h | .l | .m => 10 * d.sbu
  | .i => porcentaje 10 d.valorEnAduana
  | .j => min (d.diasDeRetraso * d.sbu) d.valorEnAduana
  | .n | .o => porcentaje 70 d.multaPenal
  | .p => 5 * d.valorEnAduana

theorem multa_por_atraso_no_pasa_del_valor (d : Datos) : multa d .j ≤ d.valorEnAduana :=
  Nat.min_le_right _ _

/-- Mercancía de US$ 3.000 con veinte días de atraso y salario de US$ 482: el tope es su valor. -/
example : multa ⟨usd 482, usd 3000, 20, 0⟩ .j = usd 3000 ∧
    multa ⟨usd 482, usd 3000, 5, 0⟩ .j = usd 2410 := by decide

/-- Art. 191, letra g): a la defraudación contravencional le toca el setenta por ciento de las
diez veces los tributos del Art. 299 del COIP. -/
def multaPorDefraudacionMenor (tributos : Nat) : Nat := porcentaje 70 (10 * tributos)

theorem defraudacion_menor_siete_veces (t : Nat) : multaPorDefraudacionMenor t = 7 * t := by
  unfold multaPorDefraudacionMenor porcentaje
  omega

/-- Art. 191, letra c): si quien comete la de la letra g) es auxiliar de un agente de aduana, se
le cancela además la credencial. -/
def cancelaCredencial (letra : Contravencion) (esAuxiliar : Bool) : Bool := letra == .g && esAuxiliar

inductive Clausura where
  | temporal (dias : Nat)
  | permanente
  deriving Repr, DecidableEq

/-- Art. 191: si se empleó un establecimiento, "clausura temporal por ocho (8) días; cuando se
trate de la segunda vez, la clausura por quince (15) días; y en el caso de una tercera ocasión,
se dispondrá el cierre permanente". Está en la letra g) y solo alcanza a las letras n) y o)
(I-3707). `vez` empieza en uno. -/
def clausura (letra : Contravencion) (usoEstablecimiento : Bool) (vez : Nat) : Option Clausura :=
  if (letra == .n || letra == .o) && usoEstablecimiento && decide (0 < vez) then
    some (if vez = 1 then .temporal 8 else if vez = 2 then .temporal 15 else .permanente)
  else none

example : clausura .o true 1 = some (.temporal 8) ∧ clausura .n true 2 = some (.temporal 15) ∧
    clausura .o true 3 = some .permanente ∧ clausura .g true 1 = none := by decide

/-! ## Art. 192: no entregar información -/

inductive EstadoDeLaInformacion where
  | clausurado
  | clausuradoYPedirAlJuez
  | levantada
  deriving Repr, DecidableEq

/-- Art. 192: se clausura el establecimiento hasta que entregue; sancionado, si no entrega "en un
plazo de treinta días", la aduana pide al Juez de Garantías Penales que ordene la entrega. Los
treinta días se leen como plazo del sancionado (I-4618). -/
def estadoInformacion (entrego : Bool) (diasDesdeLaSancion : Nat) : EstadoDeLaInformacion :=
  if entrego then .levantada
  else if diasDesdeLaSancion ≤ 30 then .clausurado
  else .clausuradoYPedirAlJuez

/-- Art. 192: "el Juez, en el plazo de 48 horas ordenará la entrega". -/
def horasParaOrdenar : Nat := 48

/-! ## Arts. 193 y 194: faltas reglamentarias -/

/-- Las faltas del Art. 193. -/
inductive Falta where
  | errorEnManifiesto
  | manifiestoTardio
  | errorEnDeclaracion
  | incumplimientoDeReglamento
  | incumplimientoContractualSinSancion
  deriving Repr, DecidableEq

/-- Art. 193, letras a) y c): el error en el manifiesto o en la declaración es falta si no es de
los que "se pueden corregir conforme las disposiciones del reglamento". Letra d): el
incumplimiento de reglamentos publicados, "siempre que no constituya una infracción de mayor
gravedad". Art. 193, letra b): el manifiesto tardío no es falta si se debe al "envío tardío por
parte del transportista efectivo". -/
def esFaltaReglamentaria (f : Falta)
    (corregible infraccionMasGrave retrasoDelTransportista : Bool) : Bool :=
  match f with
  | .errorEnManifiesto | .errorEnDeclaracion => !corregible
  | .incumplimientoDeReglamento => !infraccionMasGrave
  | .manifiestoTardio => !retrasoDelTransportista
  | _ => true

inductive Declaracion where
  | exportacion
  | reexportacion
  | importacion (valorEnAduana : Nat)
  deriving Repr, DecidableEq

/-- Art. 194: multa "equivalente al cincuenta por ciento del salario básico unificado", salvo la
letra c) en exportación, reexportación o importaciones de valor "inferior a diez salarios básicos
unificados", con "diez por ciento de la remuneración básica unificada" (I-3708). -/
def multaPorFalta (sbu : Nat) (f : Falta) (decl : Declaracion) : Nat :=
  if f = .errorEnDeclaracion then
    match decl with
    | .importacion v => if v < 10 * sbu then porcentaje 10 sbu else porcentaje 50 sbu
    | _ => porcentaje 10 sbu
  else porcentaje 50 sbu

/-- Una falta reglamentaria nunca cuesta más que la contravención de la letra a). -/
theorem falta_menor_que_contravencion (sbu : Nat) (f : Falta) (decl : Declaracion)
    (d : Datos) (h : d.sbu = sbu) : multaPorFalta sbu f decl ≤ multa d .a := by
  subst h
  rw [show multa d .a = d.sbu from rfl]
  unfold multaPorFalta porcentaje
  split
  · split
    · split <;> omega
    · omega
  · omega

/-! ## Art. 200: prescripción -/

/-- Art. 200: "La facultad para imponer sanciones por contravenciones y faltas reglamentarias
prescribe en cinco años, contados desde la fecha en que la infracción fue cometida o desde la
realización del último acto idóneo." Cuenta desde el acto idóneo si lo hubo. -/
def puedeSancionar (comision : Fecha) (ultimoActoIdoneo : Option Fecha) (hoy : Fecha) : Bool :=
  hoy.noDespues (sumarAnios (ultimoActoIdoneo.getD comision) 5)

example : puedeSancionar ⟨2026, 1, 15⟩ none ⟨2031, 1, 15⟩ = true ∧
    puedeSancionar ⟨2026, 1, 15⟩ none ⟨2031, 1, 16⟩ = false ∧
    puedeSancionar ⟨2026, 1, 15⟩ (some ⟨2026, 6, 1⟩) ⟨2031, 1, 16⟩ = true := by decide

end LeyesEcuador.COPCI
