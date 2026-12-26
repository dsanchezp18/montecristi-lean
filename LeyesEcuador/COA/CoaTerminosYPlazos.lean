import LeyesEcuador.COGEP.Recusacion
import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Términos y plazos en la administración (Código Orgánico Administrativo, Arts. 158 a 163)

Autor: Daniel Sánchez

Cómo se cuenta el tiempo ante la administración pública: el término corre en días hábiles (Arts.
158 y 159) y el plazo va de fecha a fecha, en meses o años (Arts. 158 y 160). También la ampliación
(Art. 161), la suspensión (Art. 162) y la tramitación abreviada (Art. 163).

El módulo compara estas reglas con las de otras dos leyes ya cubiertas, sin copiarlas. El término
es el del COGEP (`COGEP.enTermino`), con los feriados de dos jurisdicciones. El plazo termina el
mismo día que en el Código Tributario (`CodigoTributario.sumarMeses`), pero aquí no hay regla que lo
corra cuando ese día es inhábil (I-2002).

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha sumarMeses prorrogar limiteDeProrroga diaSiguiente)

/-! ## Art. 158: en qué unidades se fijan -/

/-- Unidad en que se fija un tiempo. -/
inductive Unidad where
  | horas
  | dias
  | meses
  | anios
  deriving Repr, DecidableEq

/-- Nombre que la ley da a ese tiempo. -/
inductive ClaseDeTiempo where
  | termino
  | plazo
  deriving Repr, DecidableEq

/-- Art. 158: "Los términos solo pueden fijarse en días y los plazos en meses o en años. Se prohíbe
la fijación de términos o plazos en horas." -/
def fijacionValida : ClaseDeTiempo → Unidad → Bool
  | .termino, .dias => true
  | .plazo, .meses => true
  | .plazo, .anios => true
  | _, _ => false

/-- La unidad ya dice cuál de los dos es: ninguna sirve para término y plazo a la vez. Por eso un
tiempo en días que la ley no nombra, o que llama plazo, se cuenta como término (I-2003). -/
theorem unidad_determina_la_clase (u : Unidad) :
    (fijacionValida .termino u && fijacionValida .plazo u) = false := by
  cases u <;> rfl

/-- Tiempos que el propio Código fija contra el Art. 158, con el número de su artículo.

Art. 133: la administración aclara de oficio "en el plazo de tres días subsiguientes a la expedición
de cualquier acto administrativo". Art. 141: inadmite una solicitud sin fundamento "en el plazo de
diez días contados a partir de su recepción". Arts. 180 y 189: la o el juzgador emite la orden "en
el término de hasta cuarenta y ocho horas". Art. 297: el informe pericial se presenta en "un plazo,
no mayor a cinco días". -/
def tiemposContrariosAlArt158 : List (Nat × ClaseDeTiempo × Unidad) :=
  [(133, .plazo, .dias), (141, .plazo, .dias), (180, .termino, .horas), (189, .termino, .horas),
    (297, .plazo, .dias)]

/-- Ninguno de esos cinco tiempos cumple la regla del propio Código. -/
theorem el_codigo_no_sigue_su_regla :
    tiemposContrariosAlArt158.all (fun t => !fijacionValida t.2.1 t.2.2) = true := by decide

/-! ## Arts. 158 y 159: el término -/

/-- Art. 159: "Los días declarados como feriados en la jurisdicción de la persona interesada, se
entenderán como tal, en la sede del órgano administrativo o viceversa." Cuentan los feriados de los
dos lugares. -/
def feriadosDelProcedimiento {α : Type} (sede persona : List α) : List α := sede ++ persona

/-- Art. 158: los términos en días "se computan a partir del día hábil siguiente a la fecha" de la
notificación, de la actuación, de la presentación o del silencio. Art. 159: "Se excluyen del cómputo
de términos los días sábados, domingos y los declarados feriados." Los días se numeran desde un
lunes, que es el día 0, como en el COGEP. -/
def enTermino (feriadosSede feriadosPersona : List Nat) (dias desde acto : Nat) : Bool :=
  COGEP.enTermino (COGEP.semanaHabil (feriadosDelProcedimiento feriadosSede feriadosPersona))
    dias desde acto

/-- Si la persona no tiene feriados propios, el término administrativo es el judicial. -/
theorem termino_igual_al_judicial (feriados : List Nat) (dias desde acto : Nat) :
    enTermino feriados [] dias desde acto =
      COGEP.enTermino (COGEP.semanaHabil feriados) dias desde acto := by
  simp [enTermino, feriadosDelProcedimiento]

/-- Los feriados de la otra jurisdicción nunca acortan el término: lo que llega a tiempo en un
proceso judicial de la sede llega a tiempo ante la administración. -/
theorem termino_no_menor_que_el_judicial (sede persona : List Nat) {dias desde acto : Nat}
    (h : COGEP.enTermino (COGEP.semanaHabil sede) dias desde acto = true) :
    enTermino sede persona dias desde acto = true := by
  have hs : ∀ d, COGEP.semanaHabil (sede ++ persona) d = true →
      COGEP.semanaHabil sede d = true := by
    intro d
    simp only [COGEP.semanaHabil, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, List.mem_append, decide_eq_false_iff_not]
    intro hd
    exact ⟨hd.1, fun hm => hd.2 (Or.inl hm)⟩
  simp only [enTermino, feriadosDelProcedimiento, COGEP.enTermino, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at *
  exact ⟨h.1, h.2.imp id fun h2 =>
    decide_eq_true <| Nat.lt_of_le_of_lt (COGEP.habiles_de_menos _ _ hs desde (acto - 1 - desde)) h2⟩

/-- Un feriado local de la persona sí cambia el resultado. Diez días notificados un lunes (día 0)
vencen el lunes 14. Si el martes 8 es feriado solo donde vive la persona, vencen el martes 15. -/
example : COGEP.enTermino (COGEP.semanaHabil []) 10 0 15 = false ∧
    enTermino [] [8] 10 0 15 = true ∧ enTermino [] [8] 10 0 16 = false := by decide

/-- Lo que cabe en días corridos cabe en el mismo número de días de término. -/
theorem dias_corridos_dentro_del_termino (sede persona : List Nat) {dias desde acto : Nat}
    (h : COGEP.enPlazo dias desde acto = true) : enTermino sede persona dias desde acto = true :=
  COGEP.plazo_dentro_de_termino _ h

/-- Último día de un término, en fechas. Es la cuenta de los días hábiles del Art. 12 del Código
Tributario, con los feriados de los dos lugares. -/
def ultimoDiaDelTermino (feriadosSede feriadosPersona : List Fecha) (desde : Fecha) (dias : Nat) :
    Fecha :=
  CodigoTributario.vencimientoEnDias (feriadosDelProcedimiento feriadosSede feriadosPersona)
    desde dias

/-- Las dos cuentas dan lo mismo en un caso con fin de semana: tres días notificados el viernes 11
de diciembre de 2026 (día 4 desde el lunes 7) vencen el miércoles 16 (día 9). -/
example : ultimoDiaDelTermino [] [] ⟨2026, 12, 11⟩ 3 = ⟨2026, 12, 16⟩ ∧
    enTermino [] [] 3 4 9 = true ∧ enTermino [] [] 3 4 10 = false := by decide

/-! ## Arts. 158 y 160: el plazo -/

/-- Art. 158: "Los plazos y los términos en días se computan a partir del día hábil siguiente a la
fecha" del hecho. Primer día que se cuenta. Vale también para los plazos en meses y años
(I-2001). -/
def inicioDelComputo (feriados : List Fecha) (hecho : Fecha) : Fecha :=
  prorrogar feriados limiteDeProrroga (diaSiguiente hecho)

/-- El primer día del cómputo es el primer día del término. -/
theorem inicio_es_primer_dia_habil (feriados : List Fecha) (hecho : Fecha) :
    inicioDelComputo feriados hecho = CodigoTributario.vencimientoEnDias feriados hecho 1 := rfl

/-- Art. 160: "El plazo se lo computará de fecha a fecha. Si en el mes de vencimiento no hay día
equivalente a aquel en que comienza el cómputo, se entiende que el plazo expira el último día del
mes." Último día de un plazo de `meses` meses. -/
def ultimoDiaDelPlazo (feriados : List Fecha) (hecho : Fecha) (meses : Nat) : Fecha :=
  sumarMeses (inicioDelComputo feriados hecho) meses

/-- Un plazo de años son doce meses por año. -/
def ultimoDiaDelPlazoEnAnios (feriados : List Fecha) (hecho : Fecha) (anios : Nat) : Fecha :=
  ultimoDiaDelPlazo feriados hecho (12 * anios)

/-- El acto se hizo dentro del plazo. -/
def enPlazoDeMeses (feriados : List Fecha) (hecho : Fecha) (meses : Nat) (acto : Fecha) : Bool :=
  acto.noDespues (ultimoDiaDelPlazo feriados hecho meses)

/-- La única diferencia con un plazo tributario que empieza el mismo día es la prórroga: el Código
Tributario corre el vencimiento al siguiente día hábil y el COA no lo dice (I-2002). -/
theorem plazo_tributario_es_el_mismo_prorrogado (feriados : List Fecha) (hecho : Fecha)
    (meses : Nat) :
    CodigoTributario.vencimientoEnMeses feriados (inicioDelComputo feriados hecho) meses =
      prorrogar feriados limiteDeProrroga (ultimoDiaDelPlazo feriados hecho meses) := rfl

/-- Si el último día es hábil, los dos plazos vencen a la vez. -/
theorem mismo_vencimiento_si_es_habil (feriados : List Fecha) (hecho : Fecha) (meses : Nat)
    (h : CodigoTributario.esHabil feriados (ultimoDiaDelPlazo feriados hecho meses) = true) :
    CodigoTributario.vencimientoEnMeses feriados (inicioDelComputo feriados hecho) meses =
      ultimoDiaDelPlazo feriados hecho meses :=
  CodigoTributario.prorrogar_habil feriados _ h

/-- El día equivalente del Art. 160 es el que usa el COGEP para el Art. 33 del Código Civil. -/
theorem mismo_dia_equivalente_que_COGEP (f : Fecha) (n : Nat) :
    let p := COGEP.ultimoDiaDelPlazo ⟨f.anio, f.mes, f.dia⟩ n
    (sumarMeses f n).anio = p.anio ∧ (sumarMeses f n).mes = p.mes ∧
      (sumarMeses f n).dia = p.dia := by
  have h1 : (f.anio * 12 + (f.mes - 1) + n) / 12 = f.anio + (f.mes - 1 + n) / 12 := by omega
  have h2 : (f.anio * 12 + (f.mes - 1) + n) % 12 = (f.mes - 1 + n) % 12 := by omega
  refine ⟨h1, ?_, ?_⟩
  · simp only [sumarMeses, COGEP.ultimoDiaDelPlazo, h2]
  · simp only [sumarMeses, COGEP.ultimoDiaDelPlazo, h1, h2]
    rfl

/-- Un mes notificado el viernes 30 de octubre de 2026 empieza el lunes 2 de noviembre y vence el
miércoles 2 de diciembre. -/
example : inicioDelComputo [] ⟨2026, 10, 30⟩ = ⟨2026, 11, 2⟩ ∧
    ultimoDiaDelPlazo [] ⟨2026, 10, 30⟩ 1 = ⟨2026, 12, 2⟩ := by decide

/-- Un mes que empieza el 30 de enero de 2026 vence el 28 de febrero, que es sábado. En materia
tributaria se corre al lunes 2 de marzo. -/
example : ultimoDiaDelPlazo [] ⟨2026, 1, 29⟩ 1 = ⟨2026, 2, 28⟩ ∧
    CodigoTributario.vencimientoEnMeses [] ⟨2026, 1, 30⟩ 1 = ⟨2026, 3, 2⟩ := by decide

set_option maxRecDepth 4000 in
/-- Treinta días de término no son un mes. Desde el martes 1 de septiembre de 2026, sin feriados, el
mes vence el 2 de octubre y el término de treinta días el 13. -/
example : ultimoDiaDelPlazo [] ⟨2026, 9, 1⟩ 1 = ⟨2026, 10, 2⟩ ∧
    ultimoDiaDelTermino [] [] ⟨2026, 9, 1⟩ 30 = ⟨2026, 10, 13⟩ := by decide

/-! ## Art. 161: ampliación -/

/-- Lo que se mira para ampliar un término o plazo. -/
structure Ampliacion where
  /-- Duración original, en su unidad. -/
  original : Nat
  /-- Tiempo que se agrega, en la misma unidad. -/
  agregado : Nat
  hayDisposicionEnContrario : Bool
  perjudicaATercero : Bool
  /-- Es el máximo para emitir y notificar el acto administrativo. -/
  esParaEmitirElActo : Bool
  /-- Si la pidió la persona interesada, si lo hizo antes del vencimiento; `none` si es de
  oficio. -/
  pedidaAntesDeVencer : Option Bool
  decididaAntesDeVencer : Bool
  deriving Repr, DecidableEq

/-- Art. 161: "pueden conceder la ampliación de los términos o plazos previstos que no excedan de la
mitad de los mismos", salvo disposición en contrario y "siempre que no perjudiquen derechos de una
tercera persona". "La petición de la persona interesada y la decisión de la ampliación se producirán
antes del vencimiento del plazo." "No se ampliará el término o plazo máximo para la emisión y
notificación del acto administrativo." -/
def ampliacionValida (a : Ampliacion) : Bool :=
  !a.hayDisposicionEnContrario && !a.perjudicaATercero && !a.esParaEmitirElActo &&
    a.pedidaAntesDeVencer.getD true && a.decididaAntesDeVencer &&
    decide (2 * a.agregado ≤ a.original)

/-- Con la ampliación, el tiempo total no pasa de una vez y media el original. -/
theorem ampliado_no_pasa_de_vez_y_media (a : Ampliacion) (h : ampliacionValida a = true) :
    2 * (a.original + a.agregado) ≤ 3 * a.original := by
  simp only [ampliacionValida, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Un término de un día no se puede ampliar: la mitad no alcanza a un día entero. -/
theorem un_dia_no_se_amplia (a : Ampliacion) (h1 : a.original = 1) (h2 : 0 < a.agregado) :
    ampliacionValida a = false := by
  cases hv : ampliacionValida a
  · rfl
  · have := ampliado_no_pasa_de_vez_y_media a hv
    omega

/-- Diez días admiten cinco más, no seis; cinco días admiten dos, no tres. Si se decide ya vencido,
no hay ampliación. -/
example : ampliacionValida ⟨10, 5, false, false, false, none, true⟩ = true ∧
    ampliacionValida ⟨10, 6, false, false, false, none, true⟩ = false ∧
    ampliacionValida ⟨5, 2, false, false, false, some true, true⟩ = true ∧
    ampliacionValida ⟨5, 3, false, false, false, some true, true⟩ = false ∧
    ampliacionValida ⟨10, 5, false, false, false, some true, false⟩ = false := by decide

/-- En juicio los términos legales no se prorrogan (COGEP, Art. 75); ante la administración sí
pueden ampliarse. -/
theorem ampliable_en_la_administracion_no_en_juicio :
    COGEP.partesPuedenModificar .legal = false ∧
      ampliacionValida ⟨10, 5, false, false, false, some true, true⟩ = true := by decide

/-! ## Art. 162: suspensión -/

/-- Los cinco supuestos del Art. 162. -/
inductive CausaDeSuspension where
  /-- Número 1: subsanar deficiencias o aportar documentos. -/
  | subsanacion
  /-- Número 2: solicitar informes. -/
  | informes
  /-- Número 3: pruebas técnicas o análisis. -/
  | pruebasTecnicas
  /-- Número 4: negociación para la terminación convencional. -/
  | negociacion
  /-- Número 5: caso fortuito o fuerza mayor. -/
  | fuerzaMayor
  deriving Repr, DecidableEq

/-- Art. 162, número 1: "el término concedido no puede superar los diez días, salvo que una norma
específica determine un término menor". -/
def maximoParaSubsanar (terminoEspecifico : Option Nat) : Nat :=
  match terminoEspecifico with
  | some t => min 10 t
  | none => 10

/-- Una norma especial solo puede acortar los diez días. -/
theorem subsanar_nunca_mas_de_diez (t : Option Nat) : maximoParaSubsanar t ≤ 10 := by
  cases t <;> simp only [maximoParaSubsanar] <;> omega

/-- Art. 162: en los números 2, 3 y 4, "cuando el órgano competente no haya concedido expresamente un
plazo para la actuación o la negociación, el procedimiento administrativo se suspenderá hasta por
tres meses". Meses de tope; `none` cuando el artículo no fija tope para la causa. -/
def topeSinPlazoConcedido : CausaDeSuspension → Option Nat
  | .informes | .pruebasTecnicas | .negociacion => some 3
  | .subsanacion | .fuerzaMayor => none

/-- Art. 162: "Los términos y plazos previstos en un procedimiento se suspenden, únicamente por el
tiempo inicialmente concedido para la actuación". Los días suspendidos son los concedidos, sin
importar cuánto tardó de verdad la actuación. -/
def vencidoConSuspension (termino transcurridos concedidos : Nat) : Bool :=
  CodigoTributario.plazoVencido termino transcurridos concedidos

/-- Pedir informes no da a la administración más tiempo que el que concedió: vencidos el término y
los días concedidos, el término está vencido. -/
theorem vence_al_sumar_lo_concedido (termino concedidos : Nat) :
    vencidoConSuspension termino (termino + concedidos) concedidos = true := by
  simp [vencidoConSuspension, CodigoTributario.plazoVencido, CodigoTributario.diasComputables]

/-- Un término de treinta días con diez de subsanación vence a los cuarenta, no a los treinta y
nueve. -/
example : vencidoConSuspension 30 39 10 = false ∧ vencidoConSuspension 30 40 10 = true := by decide

/-- Cuestiones incidentales. -/
inductive CuestionIncidental where
  | excusa
  | recusacion
  | otra
  deriving Repr, DecidableEq

/-- Art. 162: "Las cuestiones incidentales que se susciten en el procedimiento no suspenden su
tramitación, salvo las relativas a la excusa y recusación." -/
def incidenteSuspende : CuestionIncidental → Bool
  | .excusa | .recusacion => true
  | .otra => false

/-- En juicio la recusación no detiene la causa principal (COGEP, Art. 25), solo la competencia del
juez, y ni eso si es por retardo y no se ha admitido. Ante la administración sí suspende. -/
theorem recusacion_suspende_mas_que_en_juicio :
    incidenteSuspende .recusacion = true ∧ COGEP.competenciaSuspendida true true false = false := by
  decide

/-! ## Art. 163: tramitación abreviada -/

/-- Art. 163: procede "Cuando razones de interés público lo aconsejen y siempre que no se traten de
procedimientos sancionatorios o coactivos". Es facultativa. -/
def abreviadaPermitida (interesPublico sancionatorio coactivo : Bool) : Bool :=
  interesPublico && !sancionatorio && !coactivo

/-- Tiempos del procedimiento abreviado. -/
inductive TiempoDelTramite where
  | presentarSolicitudes
  | presentarRecursos
  | otro
  deriving Repr, DecidableEq

/-- Art. 163: "Los plazos previstos para esta tramitación serán los ordinarios reducidos a la mitad,
salvo los relativos a la presentación de solicitudes y recursos." La mitad de un número impar se
redondea hacia arriba (I-2004). -/
def tiempoAbreviado : TiempoDelTramite → Nat → Nat
  | .otro, n => (n + 1) / 2
  | _, n => n

/-- La abreviación nunca deja un término en cero ni lo alarga. -/
theorem abreviado_entre_uno_y_el_ordinario (t : TiempoDelTramite) {n : Nat} (h : 1 ≤ n) :
    1 ≤ tiempoAbreviado t n ∧ tiempoAbreviado t n ≤ n := by
  cases t <;> simp only [tiempoAbreviado] <;> omega

/-- Diez días para subsanar quedan en cinco y cinco en tres; los diez para apelar no cambian. -/
example : tiempoAbreviado .otro 10 = 5 ∧ tiempoAbreviado .otro 5 = 3 ∧
    tiempoAbreviado .presentarRecursos 10 = 10 := by decide

end LeyesEcuador.COA
