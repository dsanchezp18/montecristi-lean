import LeyesEcuador.CodigoCivil.CivilPrescripcionReglas
import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.COIP.Prescripcion

/-!
# Caducidad, prescripción y archivos (Ley Orgánica de la Contraloría General del Estado, Arts. 59, 62, 71, 72, 73, 74 y 82)

Autor: Daniel Sánchez

La Contraloría tiene siete años para determinar una responsabilidad, contados desde el
hecho. Lo que ya quedó firme se cobra hasta diez años después. Son dos plazos distintos: el
primero acaba con la facultad y el segundo con la deuda.

La Corte Nacional fijó que los siete años se cuentan solo desde que se
realizaron las actividades o actos (Resolución
08-2022, R.O.-2S. 216, 23-XII-2022). El texto consolidado no trae esa resolución.

El artículo que sigue al Art. 76, sobre destrucción de información clasificada, rige desde
el 1-VII-2026 y se identifica como `innumerado-tras-76-1`.

Lean prueba que las entidades privadas pueden destruir su contabilidad antes de que la
Contraloría pierda la facultad de examinarla, y que un expediente con una responsabilidad
civil recién confirmada nunca se puede destruir en los treinta días que da la ley.
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.CodigoCivil
open LeyesEcuador.CodigoCivil.PrescripcionReglas (juezLaDeclara accionInterrumpida)

/-! ## Cuentas de años -/

/-- Un plazo de `k` años cae en el mismo mes, `k` años después. -/
theorem finPlazoAnios_eq (f : Fecha) (k : Nat) (h : f.valida = true) :
    finPlazoAnios f k =
      ⟨f.anio + k, f.mes, min f.dia (diasDelMes (f.anio + k) f.mes)⟩ := by
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : (f.anio * 12 + (f.mes - 1) + 12 * k) / 12 = f.anio + k := by omega
  have hm : (f.anio * 12 + (f.mes - 1) + 12 * k) % 12 + 1 = f.mes := by omega
  simp only [finPlazoAnios, finPlazoMeses, ha, hm]

/-- Entre qué días cae el fin de un plazo de años. Lema de cálculo. -/
theorem finPlazoAnios_entre (f : Fecha) (k : Nat) (h : f.valida = true) :
    diasAntesDelAnio (f.anio + k) + diasAntesDelMesComun f.mes + min f.dia 28 ≤
        (finPlazoAnios f k).ordinal ∧
      (finPlazoAnios f k).ordinal ≤
        diasAntesDelAnio (f.anio + k) + diasAntesDelMesComun f.mes + 1 + f.dia := by
  rw [finPlazoAnios_eq f k h]
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at h
  have h28 := diasDelMes_ge (f.anio + k) f.mes
  simp only [Fecha.ordinal, diasAntesDelMes_eq _ _ h.1.1.2]
  split <;> omega

/-! ## Arts. 71 y 72: caducidad -/

/-- Delitos que nombran los Arts. 71 y 73. -/
inductive DelitoDeCorrupcion where
  | peculado
  | cohecho
  | concusion
  | enriquecimientoIlicito
  deriving Repr, DecidableEq

/-- Art. 71: la facultad para determinar responsabilidades "caducará en siete años contados
desde la fecha en que se hubieren realizado dichas actividades o actos". La determinación "en
los casos en que se presuma la existencia de delitos de peculado, cohecho, concusión y
enriquecimiento ilícito, estará sujeta a los plazos y caducidades establecidas en este
artículo". Por eso el delito que se presume no cambia el resultado. Los años van de fecha a
fecha (Art. 33 del Código Civil). -/
def caducoLaFacultad (_sePresume : Option DelitoDeCorrupcion) (hecho hoy : Fecha) : Bool :=
  derechoNacidoOExpirado (finPlazoAnios hecho 7) hoy

/-- Un acto del 10 de marzo de 2019 se puede examinar hasta el 10 de marzo de 2026. -/
example : caducoLaFacultad none ⟨2019, 3, 10⟩ ⟨2026, 3, 10⟩ = false ∧
    caducoLaFacultad none ⟨2019, 3, 10⟩ ⟨2026, 3, 11⟩ = true := by decide

/-- Categoría del COIP de cada delito. -/
def enElCOIP : DelitoDeCorrupcion → COIP.Categoria
  | .peculado => .peculado
  | .cohecho => .cohecho
  | .concusion => .concusion
  | .enriquecimientoIlicito => .enriquecimientoIlicito

/-- A los siete años la Contraloría pierde la facultad de señalar un peculado, pero la acción
penal por ese peculado no prescribe nunca (COIP, Art. 16). -/
theorem caduca_aunque_el_delito_no_prescriba (d : DelitoDeCorrupcion) (hecho hoy : Fecha)
    (h : caducoLaFacultad none hecho hoy = true) :
    caducoLaFacultad (some d) hecho hoy = true ∧ COIP.imprescriptible (enElCOIP d) = true := by
  refine ⟨h, ?_⟩
  cases d <;> rfl

/-- Art. 72: "la caducidad será declarada de oficio o a petición de parte". La Contraloría y
los tribunales deben declararla aunque nadie la pida. -/
def debeDeclararseLaCaducidad (caduco _laPidieron : Bool) : Bool := caduco

/-- Es al revés que la prescripción civil, que el juez no declara si no se alega (Código Civil,
Art. 2393). -/
theorem caducidad_de_oficio_prescripcion_civil_no :
    debeDeclararseLaCaducidad true false = true ∧ juezLaDeclara true false false true = false := by
  decide

/-- Art. 71, inciso final: "La Contraloría General del Estado se pronunciará en el plazo no
mayor a tres años, respecto de la declaración patrimonial juramentada en los casos de los
ciudadanos elegidos por votación popular, presentada al término de sus funciones." -/
def pronunciamientoSobreElegidoATiempo (presentacion pronunciamiento : Fecha) : Bool :=
  actoEnPlazo (finPlazoAnios presentacion 3) pronunciamiento

example : pronunciamientoSobreElegidoATiempo ⟨2023, 5, 14⟩ ⟨2026, 5, 14⟩ = true ∧
    pronunciamientoSobreElegidoATiempo ⟨2023, 5, 14⟩ ⟨2026, 5, 15⟩ = false := by decide

/-- Art. 59: los errores aritméticos se rectifican "en cualquier tiempo, dentro de los plazos de
prescripción y caducidad, de oficio o a petición de parte". "En cualquier tiempo" tiene, entonces,
un límite. -/
def puedeRectificarse (esErrorAritmetico caducoOPrescribio : Bool) : Bool :=
  esErrorAritmetico && !caducoOPrescribio

/-! ## Arts. 62, 73 y 74: prescripción de lo que ya quedó firme -/

/-- Art. 73: las obligaciones "prescribirán en diez años contados desde la fecha en que la
determinación confirmatoria de la responsabilidad civil culposa se hubiere ejecutoriado". Las
originadas en delitos de peculado, cohecho, concusión y enriquecimiento ilícito, "establecidos en
sentencia judicial ejecutoriada, serán imprescriptibles". `desde` es la ejecutoria o la última
interrupción, que hace contar los diez años de nuevo (I-2821). -/
def obligacionPrescribio (delitoEnSentencia : Option DelitoDeCorrupcion) (desde hoy : Fecha) :
    Bool :=
  delitoEnSentencia.isNone && derechoNacidoOExpirado (finPlazoAnios desde 10) hoy

example : obligacionPrescribio none ⟨2016, 6, 1⟩ ⟨2026, 6, 1⟩ = false ∧
    obligacionPrescribio none ⟨2016, 6, 1⟩ ⟨2026, 6, 2⟩ = true ∧
    obligacionPrescribio (some .cohecho) ⟨1996, 6, 1⟩ ⟨2026, 6, 2⟩ = false := by decide

/-- La deuda que nace de una sentencia por uno de los cuatro delitos no prescribe. -/
theorem deuda_por_corrupcion_no_prescribe (d : DelitoDeCorrupcion) (desde hoy : Fecha) :
    obligacionPrescribio (some d) desde hoy = false := rfl

/-- Art. 74: interrumpen la prescripción "el reconocimiento expreso o tácito de la obligación por
parte del deudor" y "la citación legal del auto de pago". La citación no interrumpe "cuando la
ejecución coactiva hubiere dejado de continuarse por más de cinco años, salvo que la suspensión
hubiere sido ordenada por decisión judicial". `mesesSinContinuar` cuenta la fracción de mes como un
mes entero: cinco años exactos son 60 y cinco años y un día son 61. -/
def interrumpeLaPrescripcion (reconocio citacionLegal : Bool) (mesesSinContinuar : Nat)
    (suspendidaPorUnJuez : Bool) : Bool :=
  reconocio || (citacionLegal && (decide (mesesSinContinuar ≤ 60) || suspendidaPorUnJuez))

example : interrumpeLaPrescripcion false true 60 false = true ∧
    interrumpeLaPrescripcion false true 61 false = false ∧
    interrumpeLaPrescripcion false true 61 true = true := by decide

/-- La Contraloría puede abandonar el cobro más tiempo que un acreedor común: todo lo que
interrumpe la prescripción según el Art. 2418 del Código Civil la interrumpe también aquí. -/
theorem lo_que_interrumpe_en_lo_civil_interrumpe_aqui (r c desistio absuelto juez : Bool) (m : Nat)
    (h : accionInterrumpida r c desistio m absuelto = true) :
    interrumpeLaPrescripcion r c m juez = true := by
  simp only [accionInterrumpida, interrumpeCivilmente, interrumpeLaPrescripcion, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1.1.1, Or.inl (by omega)⟩

/-- Con cuatro años de abandono, la citación civil ya no interrumpe y la de la Contraloría sí. -/
example : accionInterrumpida false true false 48 false = false ∧
    interrumpeLaPrescripcion false true 48 false = true := by decide

/-- Art. 62: la notificación de la providencia que concede el recurso de revisión "interrumpirá los
plazos de caducidad y prescripción, previstos en esta Ley".

Art. 73: mientras se tramita la impugnación o la revisión "se interrumpe el plazo de prescripción
establecido en el primer inciso". La interposición sola no interrumpe. -/
def laRevisionInterrumpe (interpuesta concedidaYNotificada : Bool) : Bool :=
  interpuesta && concedidaYNotificada

/-! ## Art. 82: cuánto se guardan los registros -/

/-- Art. 82: las personas jurídicas privadas que recibieron recursos públicos "deberán conservar por
cinco años, la contabilidad, registros y respaldos suficientes". El artículo no dice desde cuándo;
el modelo cuenta desde la operación registrada (I-2820). -/
def debeConservarRegistros (operacion hoy : Fecha) : Bool :=
  actoEnPlazo (finPlazoAnios operacion 5) hoy

/-- La obligación de guardar los papeles termina antes que la facultad de examinarlos: para toda
operación, el último día de los cinco años cae antes que el último de los siete. -/
theorem los_registros_vencen_antes (f : Fecha) (h : f.valida = true) :
    (finPlazoAnios f 5).ordinal < (finPlazoAnios f 7).ordinal := by
  have h5 := (finPlazoAnios_entre f 5 h).2
  have h7 := (finPlazoAnios_entre f 7 h).1
  have s5 := diasAntesDelAnio_succ (f.anio + 5)
  have s6 := diasAntesDelAnio_succ (f.anio + 6)
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at h
  have h31 := diasDelMes_le f.anio f.mes
  simp only [Nat.add_assoc, Nat.reduceAdd] at s5 s6
  split at s5 <;> split at s6 <;> omega

/-- El primer día en que una fundación puede botar la contabilidad de una operación, la
Contraloría todavía puede glosarla. -/
example : debeConservarRegistros ⟨2020, 3, 10⟩ ⟨2025, 3, 11⟩ = false ∧
    caducoLaFacultad none ⟨2020, 3, 10⟩ ⟨2025, 3, 11⟩ = false := by decide

/-! ## Artículo innumerado después del Art. 76: destruir información clasificada -/

/-- Un expediente con información confidencial, reservada, secreta o secretísima. -/
structure ExpedienteClasificado where
  concluidoYEjecutoriado : Bool
  procesosJudicialesPendientes : Bool
  investigacionesPenalesVigentes : Bool
  /-- Tiene responsabilidades o indicios que todavía no prescriben. -/
  responsabilidadesNoPrescritas : Bool
  deriving Repr, DecidableEq

/-- `innumerado-tras-76-1`: la Contraloría elimina los documentos clasificados "una vez concluidos y
ejecutoriados conforme al ordenamiento jurídico". No puede eliminar información "relacionada con
procesos judiciales pendientes, investigaciones penales vigentes, responsabilidades civiles,
administrativas o indicios de responsabilidad penal no prescritos". -/
def puedeEliminarse (e : ExpedienteClasificado) : Bool :=
  e.concluidoYEjecutoriado && !e.procesosJudicialesPendientes &&
    !e.investigacionesPenalesVigentes && !e.responsabilidadesNoPrescritas

/-- `innumerado-tras-76-1`: la eliminación va "dentro del plazo máximo de treinta (30) días
calendario". Se cuenta desde que el expediente queda concluido y ejecutoriado (I-2822). -/
def eliminadoATiempo (ejecutoria eliminacion : Fecha) : Bool :=
  decide (ejecutoria.ordinal < eliminacion.ordinal ∧
    eliminacion.ordinal ≤ ejecutoria.ordinal + 30)

/-- Si el expediente confirmó una responsabilidad civil, los treinta días nunca alcanzan: la
obligación dura diez años y mientras no prescriba nada se puede destruir. -/
theorem con_responsabilidad_confirmada_no_se_elimina (ejecutoria hoy : Fecha)
    (e : ExpedienteClasificado) (hv : ejecutoria.valida = true)
    (h : eliminadoATiempo ejecutoria hoy = true)
    (hr : e.responsabilidadesNoPrescritas = !obligacionPrescribio none ejecutoria hoy) :
    puedeEliminarse e = false := by
  have h10 := (finPlazoAnios_entre ejecutoria 10 hv).1
  have h0 := (finPlazoAnios_entre ejecutoria 0 hv).2
  have he : (finPlazoAnios ejecutoria 0) = ejecutoria := by
    rw [finPlazoAnios_eq ejecutoria 0 hv]
    simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [Nat.add_zero, Nat.min_eq_left hv.2]
  rw [he] at h0
  have hd : diasAntesDelAnio (ejecutoria.anio + 10) ≥ diasAntesDelAnio ejecutoria.anio + 3650 := by
    simp only [diasAntesDelAnio]
    omega
  simp only [eliminadoATiempo, decide_eq_true_eq] at h
  simp only [Fecha.valida, Bool.and_eq_true, decide_eq_true_eq] at hv
  have h31 := diasDelMes_le ejecutoria.anio ejecutoria.mes
  have hn : obligacionPrescribio none ejecutoria hoy = false := by
    simp only [obligacionPrescribio, Option.isNone_none, Bool.true_and, derechoNacidoOExpirado,
      decide_eq_false_iff_not]
    simp only [Nat.add_zero] at h0
    omega
  simp [puedeEliminarse, hr, hn]

end LeyesEcuador.Contraloria
