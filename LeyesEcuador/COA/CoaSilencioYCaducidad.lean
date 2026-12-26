import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.COA.CoaActoAdministrativo
import LeyesEcuador.CodigoTributario.CTribReforma2026
import LeyesEcuador.COOTAD.CootadReformaGestion

/-!
# Resolver a tiempo: silencio, abandono y caducidad (Código Orgánico Administrativo, Arts. 201 a 216)

Autor: Daniel Sánchez

Cuánto tiempo tiene la administración para resolver y qué pasa si no lo hace. Si una persona pidió
algo, el silencio de treinta días hábiles vale como un sí (Art. 207). Si el procedimiento lo abrió
la administración, el retraso lo hace caducar (Arts. 208 y 213). Si quien pidió deja de impulsar,
hay abandono (Art. 212).

Los treinta días del silencio y el mes para resolver se cuentan desde momentos distintos, así que el
silencio puede ganarle a la administración antes de que venza su propio plazo (I-2012).

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha)

/-! ## Arts. 202 a 204 y 206: plazo para resolver -/

/-- Art. 202: "El vencimiento de los plazos previstos para resolver no exime al órgano competente de
su obligación de emitir el acto administrativo." Tampoco "la falta u oscuridad de la ley". -/
def debeResolver (_plazoVencido _leyOscura : Bool) : Bool := true

/-- Art. 203: el acto "se expedirá y notificará en el plazo máximo de un mes, contado a partir de
terminado el plazo de la prueba". Art. 204: si lo exige el número de personas o la complejidad, "se
puede ampliar el plazo hasta dos meses". El total con la ampliación es de dos meses (I-2011). -/
def mesesParaResolver (ampliado : Bool) : Nat := if ampliado then 2 else 1

/-- Último día para notificar la resolución. -/
def finParaResolver (feriados : List Fecha) (finDeLaPrueba : Fecha) (ampliado : Bool) : Fecha :=
  ultimoDiaDelPlazo feriados finDeLaPrueba (mesesParaResolver ampliado)

/-- La ampliación del Art. 204 puede duplicar el plazo. La general del Art. 161 solo llega a la mitad
y no sirve para este plazo. -/
theorem ampliacion_extraordinaria :
    mesesParaResolver true = 2 * mesesParaResolver false ∧
      ampliacionValida ⟨2, 1, false, false, true, none, true⟩ = false := by decide

/-- Art. 206: en una emergencia motivada se puede resolver "sin sujetarse a los requisitos y
formalidades del procedimiento administrativo". Si el acto afecta derechos individuales, "la
Administración requerirá autorización judicial". -/
def resolucionDeEmergenciaValida (emergenciaMotivada afectaDerechosIndividuales
    autorizacionJudicial : Bool) : Bool :=
  emergenciaMotivada && (!afectaDerechosIndividuales || autorizacionJudicial)

/-! ## Art. 207: silencio administrativo positivo -/

/-- Art. 207: "deberán ser resueltos en el término de treinta (30) días". -/
def terminoDelSilencio : Nat := 30

/-- Un reclamo o pedido. Los días se numeran desde un lunes, que es el día 0. -/
structure Pedido where
  presentacion : Nat
  /-- Día en que se notificó la decisión, si se notificó. -/
  notificada : Option Nat
  esAccesoAInformacionPublica : Bool
  /-- El acto presunto tendría una causal de nulidad del Código. -/
  incurriaEnNulidad : Bool
  deriving Repr, DecidableEq

/-- Venció el término sin que se hubiera notificado la decisión. -/
def silencioVencido (cal : COGEP.Calendario) (p : Pedido) (hoy : Nat) : Bool :=
  let fuera := fun d => decide (p.presentacion < d) &&
    !COGEP.enTermino cal terminoDelSilencio p.presentacion d
  fuera hoy && (match p.notificada with
    | none => true
    | some n => fuera n)

/-- Art. 207: los reclamos o pedidos, "con excepción de las solicitudes de acceso a la información
pública", se resuelven en treinta días, "vencido el cual, sin que se haya notificado la decisión que
lo resuelva, se entenderá que es positiva". El acto presunto "no debe incurrir en ninguna de las
causales de nulidad prescritas por este Código". -/
def silencioPositivo (cal : COGEP.Calendario) (p : Pedido) (hoy : Nat) : Bool :=
  !p.esAccesoAInformacionPublica && !p.incurriaEnNulidad && silencioVencido cal p hoy

/-- Presentado un lunes, sin feriados, el término vence el lunes de seis semanas después (día 42) y
el silencio se produce el martes. Notificar el último día lo impide; notificar después, no. -/
example : silencioPositivo (COGEP.semanaHabil []) ⟨0, none, false, false⟩ 42 = false ∧
    silencioPositivo (COGEP.semanaHabil []) ⟨0, none, false, false⟩ 43 = true ∧
    silencioPositivo (COGEP.semanaHabil []) ⟨0, some 42, false, false⟩ 60 = false ∧
    silencioPositivo (COGEP.semanaHabil []) ⟨0, some 43, false, false⟩ 60 = true := by decide

/-- El silencio no concede lo que la ley no permite conceder. -/
theorem silencio_no_sana_nulidades (cal : COGEP.Calendario) (p : Pedido) (hoy : Nat)
    (h : p.incurriaEnNulidad = true) : silencioPositivo cal p hoy = false := by
  simp [silencioPositivo, h]

/-- Producido el silencio, no se pierde con el paso del tiempo. -/
theorem silencio_permanece (cal : COGEP.Calendario) (p : Pedido) {hoy luego : Nat}
    (hl : hoy ≤ luego) (h : silencioPositivo cal p hoy = true) :
    silencioPositivo cal p luego = true := by
  simp only [silencioPositivo, silencioVencido, Bool.and_eq_true, decide_eq_true_eq] at *
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  refine ⟨h1, ⟨by omega, ?_⟩, h4⟩
  cases ht : COGEP.enTermino cal terminoDelSilencio p.presentacion luego
  · rfl
  · rw [COGEP.enTermino_antes cal h2 hl ht] at h3
    exact h3

/-- El permiso para antenas del COOTAD (Art. 363.1) es este mismo silencio, con las zonas prohibidas
como límite. -/
theorem permiso_de_antenas_es_este_silencio (cal : COGEP.Calendario) (r hoy : Nat)
    (n : Option Nat) (zona : Bool) :
    COOTAD.permisoPorSilencio cal r hoy n zona = silencioPositivo cal ⟨r, n, false, zona⟩ hoy := by
  cases n <;> simp [COOTAD.permisoPorSilencio, silencioPositivo, silencioVencido,
    COOTAD.terminoParaResolverPermiso, terminoDelSilencio, Bool.and_assoc]

/-- Un reclamo tributario también se acepta por silencio, pero a los 120 días hábiles (Código
Tributario, Art. 132): cuatro veces más que aquí. -/
theorem silencio_tributario_cuatro_veces_mas_largo :
    CodigoTributario.diasParaResolverReclamo = 4 * terminoDelSilencio := by decide

set_option maxRecDepth 4000 in
/-- El silencio puede llegar antes de que venza el plazo para resolver. Un pedido presentado el
martes 1 de septiembre de 2026 queda aceptado si no hay respuesta hasta el 13 de octubre. Con prueba
de treinta días hábiles, el mes para resolver vence el 14 de noviembre. -/
theorem silencio_antes_del_plazo_para_resolver :
    ultimoDiaDelTermino [] [] ⟨2026, 9, 1⟩ terminoDelSilencio = ⟨2026, 10, 13⟩ ∧
      finParaResolver [] (ultimoDiaDelTermino [] [] ⟨2026, 9, 1⟩ 30) false = ⟨2026, 11, 14⟩ := by
  decide

/-- Art. 207: el acto presunto es "título de ejecución en la vía judicial". La solicitud lleva "una
declaración, bajo juramento, de que no le ha sido notificada la decisión dentro del término
previsto" y "el original de la petición en la que aparezca la fe de recepción". Si el acto tiene
vicios inconvalidables, "el juzgador declarará la inejecutabilidad del acto presunto". -/
def ejecutableAnteJuez (cal : COGEP.Calendario) (p : Pedido) (hoy : Nat)
    (declaracionJurada originalConFeDeRecepcion : Bool) : Bool :=
  silencioPositivo cal p hoy && declaracionJurada && originalConFeDeRecepcion

/-! ## Arts. 208 a 210: otros efectos de no resolver -/

/-- Procedimientos en los que la administración no resolvió. -/
inductive ProcedimientoSinResolver where
  | reclamoOPedido
  | accesoAInformacionPublica
  /-- Autorización prevista en el ordenamiento, pedida por la persona. -/
  | autorizacion
  /-- Apelación contra la estimación por silencio de una solicitud. -/
  | apelacionDelSilencio
  /-- De oficio, del que puede nacer un derecho. -/
  | deOficioFavorable (comparecio : Bool)
  /-- De oficio, sancionador o de gravamen. -/
  | deOficioGravoso
  /-- Pedido de suspender el acto que se impugna (Art. 229). -/
  | suspensionDelActo
  /-- Recurso extraordinario de revisión (Arts. 233 y 234). -/
  | recursoDeRevision
  deriving Repr, DecidableEq

/-- Lo que resulta. -/
inductive EfectoDeNoResolver where
  | aceptado
  | rechazado
  | caducado
  /-- El Código no le da efecto. -/
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 207: el pedido se entiende positivo, menos el de información pública. Art. 208: en los de
oficio, "los interesados que hayan comparecido deben entender estimadas sus pretensiones, por
silencio administrativo"; en los sancionadores o de gravamen "se produce la caducidad". Art. 209: la
autorización "se entiende aprobada", y la apelación "contra la estimación por silencio
administrativo de una solicitud" se entiende aprobada si no hay resolución expresa (I-2013).

Art. 213: los demás procedimientos de oficio "se entienden caducados" dos meses después de vencido
el plazo para resolver (I-2014). Es lo que pasa con uno favorable en el que nadie compareció.

Art. 229: la falta de resolución del pedido de suspensión "se entenderá como negativa tácita". Art.
233: el recurso de revisión sin admitir "se entenderá desestimado". Art. 234: admitido y sin
resolver, también. -/
def efectoDeNoResolver : ProcedimientoSinResolver → EfectoDeNoResolver
  | .reclamoOPedido | .autorizacion | .apelacionDelSilencio => .aceptado
  | .deOficioFavorable comparecio => if comparecio then .aceptado else .caducado
  | .deOficioGravoso => .caducado
  | .accesoAInformacionPublica => .ninguno
  | .suspensionDelActo | .recursoDeRevision => .rechazado

/-- En un procedimiento de oficio favorable, quien compareció gana por silencio. Si nadie
compareció, el procedimiento caduca. -/
example : efectoDeNoResolver (.deOficioFavorable true) = .aceptado ∧
    efectoDeNoResolver (.deOficioFavorable false) = .caducado := by decide

/-- El silencio solo vale como un no en dos casos: el pedido de suspender un acto y el recurso
extraordinario de revisión. -/
theorem silencio_negativo_solo_en_dos_casos (p : ProcedimientoSinResolver) :
    efectoDeNoResolver p = .rechazado ↔ p = .suspensionDelActo ∨ p = .recursoDeRevision := by
  cases p with
  | deOficioFavorable c => cases c <;> decide
  | _ => decide

/-- Art. 210: "En los casos de silencio administrativo positivo, la resolución expresa, posterior a
la producción del acto, solo puede dictarse de ser confirmatoria." -/
def resolucionTardiaValida (cal : COGEP.Calendario) (p : Pedido) (dia : Nat) (confirma : Bool) :
    Bool :=
  !silencioPositivo cal { p with notificada := none } dia || confirma

/-- Una negativa que llega un día tarde ya no vale. -/
example : resolucionTardiaValida (COGEP.semanaHabil []) ⟨0, none, false, false⟩ 42 false = true ∧
    resolucionTardiaValida (COGEP.semanaHabil []) ⟨0, none, false, false⟩ 43 false = false ∧
    resolucionTardiaValida (COGEP.semanaHabil []) ⟨0, none, false, false⟩ 43 true = true := by
  decide

/-- La negativa tardía es además causal de nulidad: contradice el acto presunto (Art. 105,
número 6). -/
theorem negativa_tardia_es_nula (g : Bool) :
    suerteDelActo { sinVicios with contradiceActoPresunto := true } g = .nulo := by
  cases g <;> rfl

/-- Art. 210: el acto presunto genera "efectos desde el día siguiente al vencimiento del plazo
máximo". -/
def efectosDelActoPresuntoDesde (feriadosSede feriadosPersona : List Fecha) (presentacion : Fecha) :
    Fecha :=
  CodigoTributario.diaSiguiente
    (ultimoDiaDelTermino feriadosSede feriadosPersona presentacion terminoDelSilencio)

set_option maxRecDepth 4000 in
example : efectosDelActoPresuntoDesde [] [] ⟨2026, 9, 1⟩ = ⟨2026, 10, 14⟩ := by decide

/-! ## Arts. 211 y 212: desistimiento y abandono -/

/-- Art. 211: se puede desistir "cuando no esté prohibido por la ley" y "en cualquier momento antes de
que se notifique el acto administrativo". Los días se numeran. -/
def desistimientoAdmisible (prohibidoPorLaLey : Bool) (desistimiento : Nat)
    (notificacionDelActo : Option Nat) : Bool :=
  !prohibidoPorLaLey && (match notificacionDelActo with
    | some n => decide (desistimiento < n)
    | none => true)

/-- El mismo día de la notificación ya es tarde. -/
example : desistimientoAdmisible false 9 (some 10) = true ∧
    desistimientoAdmisible false 10 (some 10) = false := by decide

/-- Alcance del desistimiento. -/
inductive AlcanceDelDesistimiento where
  | total
  | parcial
  deriving Repr, DecidableEq

/-- Art. 211: "Si no se precisa, se considera que se trata de un desistimiento total." -/
def alcanceDelDesistimiento (indicado : Option AlcanceDelDesistimiento) : AlcanceDelDesistimiento :=
  indicado.getD .total

/-- Art. 211: quien desiste "no puede volver a plantear, igual pretensión, en otro procedimiento con
el mismo objeto y causa". -/
def puedeReplantear (desistio igualPretension mismoObjetoYCausa : Bool) : Bool :=
  !(desistio && igualPretension && mismoObjetoYCausa)

/-- Estado de un procedimiento que la persona dejó de impulsar. -/
structure SinImpulso where
  loInicioLaPersona : Bool
  ultimoImpulso : Fecha
  pronunciamientoPendiente : Bool
  impulsoNecesario : Bool
  /-- Hay resolución en firme en la ejecución. -/
  resolucionEnFirme : Bool
  deriving Repr, DecidableEq

/-- Art. 212: hay abandono "en los procedimientos iniciados por solicitud de la persona interesada,
cuando esta deje de impulsarlo por dos meses, a excepción de los casos en que las administraciones
públicas tengan pronunciamientos pendientes o por el estado del procedimiento no sea necesario el
impulso". "No operará el abandono cuando haya resolución en firme en la ejecución." -/
def hayAbandono (feriados : List Fecha) (s : SinImpulso) (hoy : Fecha) : Bool :=
  s.loInicioLaPersona && !s.pronunciamientoPendiente && s.impulsoNecesario &&
    !s.resolucionEnFirme && !enPlazoDeMeses feriados s.ultimoImpulso 2 hoy

/-- Mientras la administración deba una respuesta, la persona no abandona nada. -/
theorem sin_respuesta_no_hay_abandono (fs : List Fecha) (s : SinImpulso) (hoy : Fecha)
    (h : s.pronunciamientoPendiente = true) : hayAbandono fs s hoy = false := by
  simp [hayAbandono, h]

/-! ## Art. 213: caducidad del procedimiento de oficio -/

/-- Art. 213: los procedimientos de oficio "se entienden caducados" "en dos meses contados a partir
de la expiración del plazo máximo para dictar el acto administrativo". Último día antes de
caducar (I-2014). -/
def finAntesDeCaducar (feriados : List Fecha) (finDeLaPrueba : Fecha) (ampliado : Bool) : Fecha :=
  ultimoDiaDelPlazo feriados (finParaResolver feriados finDeLaPrueba ampliado) 2

def procedimientoCaducado (feriados : List Fecha) (finDeLaPrueba : Fecha) (ampliado : Bool)
    (hoy : Fecha) : Bool :=
  !hoy.noDespues (finAntesDeCaducar feriados finDeLaPrueba ampliado)

/-- Si la prueba termina el lunes 2 de marzo de 2026, la administración debe notificar hasta el 3 de
abril y el procedimiento caduca después del 6 de junio. -/
example : finParaResolver [] ⟨2026, 3, 2⟩ false = ⟨2026, 4, 3⟩ ∧
    finAntesDeCaducar [] ⟨2026, 3, 2⟩ false = ⟨2026, 6, 6⟩ ∧
    procedimientoCaducado [] ⟨2026, 3, 2⟩ false ⟨2026, 6, 6⟩ = false ∧
    procedimientoCaducado [] ⟨2026, 3, 2⟩ false ⟨2026, 6, 7⟩ = true := by decide

/-! ## Art. 216: terminación convencional -/

/-- Art. 216: cabe un convenio "siempre y cuando no sea contrario a la ley y verse sobre materias que
sean susceptibles de transacción". -/
def convenioValido (contrarioALaLey transigible : Bool) : Bool := !contrarioALaLey && transigible

end LeyesEcuador.COA
