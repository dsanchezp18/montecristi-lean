import LeyesEcuador.COGEP.Demanda

/-!
# Solicitudes, personas interesadas y representación (Código Orgánico Administrativo, Arts. 22, 27 a 30, 36 y 137 a 157)

Autor: Daniel Sánchez

Qué puede pedir y qué no puede pedir la administración a quien presenta una solicitud: cuándo puede
negarse a recibirla, qué puede mandar a completar, qué pasa si no se completa y quién habla por la
persona interesada.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 22, 27 a 30 y 36: reglas de los principios -/

/-- Art. 22: los derechos "no se afectarán por errores u omisiones de los servidores públicos en los
procedimientos administrativos, salvo que el error u omisión haya sido inducido por culpa grave o
dolo de la persona interesada". -/
def errorAfectaElDerecho (inducidoPorCulpaGraveODolo : Bool) : Bool := inducidoPorCulpaGraveODolo

/-- Art. 27: el nivel superior interviene cuando los objetivos "no puedan ser alcanzados en los
niveles inferiores" o "En caso de falta temporal de la administración pública competente". Con
competencias concurrentes, "actuará la administración pública más cercana al domicilio de las
personas". -/
def intervieneElNivelSuperior (elInferiorAlcanzaElObjetivo faltaTemporalDelInferior : Bool) :
    Bool :=
  !elInferiorAlcanzaElObjetivo || faltaTemporalDelInferior

/-- Partidas y documentos que una entidad podría pedir. -/
inductive DocumentoPedido where
  /-- Partida actualizada de nacimiento, de estado civil o de defunción. -/
  | partidaActualizada
  | partidaDeNacimiento
  | documentoYaAcreditadoEnLaEntidad
  deriving Repr, DecidableEq

/-- Art. 36: no se pueden exigir "partidas actualizadas de nacimiento, de estado civil o defunción,
salvo el caso de cambio de estado civil". "Tampoco se exigirá partida de nacimiento cuando se
presente la cédula de identidad ni documentos acreditados dentro de la misma Administración." -/
def puedeExigirse (cambioDeEstadoCivil presentaCedula : Bool) : DocumentoPedido → Bool
  | .partidaActualizada => cambioDeEstadoCivil
  | .partidaDeNacimiento => !presentaCedula
  | .documentoYaAcreditadoEnLaEntidad => false

/-- Con la cédula en mano y sin cambio de estado civil, no se puede pedir ninguna partida. -/
theorem con_cedula_no_se_piden_partidas (d : DocumentoPedido) :
    puedeExigirse false true d = false := by
  cases d <;> rfl

/-- Art. 28: una administración puede negar la asistencia que otra le pide "cuando la administración
pública de la que se solicita no esté expresamente facultada para prestarla, no disponga de medios
suficientes para ello o cuando, de hacerlo, causaría un perjuicio grave a los intereses cuya tutela
tiene encomendada o al cumplimiento de sus propias funciones". -/
def puedeNegarAsistencia (facultada conMedios causaPerjuicioGrave : Bool) : Bool :=
  !facultada || !conMedios || causaPerjuicioGrave

/-- Art. 29: "Son infracciones administrativas las acciones u omisiones previstas en la ley." "Las
normas que prevén infracciones y sanciones no son susceptibles de aplicación analógica, tampoco de
interpretación extensiva." -/
def esInfraccion (previstaEnLaLey _parecidaAUnaPrevista : Bool) : Bool := previstaEnLaLey

/-- Parecerse a una infracción no es cometerla. -/
theorem sin_analogia : esInfraccion false true = false := rfl

/-- Art. 30: "Los hechos que constituyan infracción administrativa serán sancionados de conformidad
con lo previsto en las disposiciones vigentes en el momento de producirse." "Las disposiciones
sancionadoras producen efecto retroactivo en cuanto favorezcan al presunto infractor." Con normas
que solo cambian la cuantía, se aplica la menor. -/
def sancionAplicable (alCometerla posterior : Nat) : Nat := min alCometerla posterior

/-- Una reforma puede bajar la sanción de un hecho anterior, no subirla. -/
theorem reforma_nunca_agrava (a p : Nat) : sancionAplicable a p ≤ a := Nat.min_le_left a p

/-! ## Arts. 137 y 138: audiencias y recepción -/

/-- Art. 137: la competencia de convocar a audiencias "es facultativa", "salvo los procedimientos
regulados en la Ley Orgánica de Movilidad Humana, en los que, por disposición de la norma, la
realización de la audiencia es de carácter obligatorio". -/
def audienciaObligatoria (esDeMovilidadHumana : Bool) : Bool := esDeMovilidadHumana

/-- Art. 138: las administraciones "no pueden negarse a recibir los escritos que la persona
interesada presente, salvo el caso en que no se haya consignado el lugar de la notificación". -/
def puedeNegarseARecibir (consignaLugarDeNotificacion : Bool) : Bool := !consignaLugarDeNotificacion

/-! ## Arts. 140 y 141: subsanación -/

/-- Lo que falta en una solicitud, según el Art. 141. -/
structure Faltante where
  /-- Número 1: la propia administración lo tiene o debe tenerlo. -/
  loTieneLaAdministracion : Bool
  /-- Número 2: el requisito está previsto. -/
  previstoEnLaNorma : Bool
  /-- Número 3: ya se demostró su cumplimiento por otro medio de prueba. -/
  yaDemostradoPorOtroMedio : Bool
  /-- Número 4: ya se enmendó según las instrucciones de la misma administración. -/
  yaEnmendadoComoSeIndico : Bool
  deriving Repr, DecidableEq

/-- Art. 141: se prohíbe disponer la subsanación respecto de "Información o documentos que la misma
administración pública posee o debe mantener en sus archivos o bases de datos"; "Requisitos
materiales que no se encuentren previstos"; "La forma de acreditar los requisitos materiales" si ya
se demostró su cumplimiento; y "Una actuación enmendada por la persona interesada de acuerdo con las
instrucciones" anteriores. -/
def puedePedirSubsanacion (f : Faltante) : Bool :=
  !f.loTieneLaAdministracion && f.previstoEnLaNorma && !f.yaDemostradoPorOtroMedio &&
    !f.yaEnmendadoComoSeIndico

/-- Pedir copia de un documento que la entidad ya tiene está prohibido, aunque una norma lo exija. -/
example : puedePedirSubsanacion ⟨true, true, false, false⟩ = false ∧
    puedePedirSubsanacion ⟨false, true, false, false⟩ = true := by decide

/-- Art. 140: se notifica a la persona "para que en el término de diez días, subsane su omisión". -/
def terminoParaSubsanar : Nat := 10

/-- Qué pasa con una solicitud incompleta. -/
inductive SuerteDeLaSolicitud where
  | sigue
  | desistida
  /-- La administración la archivó o devolvió sin pedir que se complete. -/
  | archivoProhibido
  deriving Repr, DecidableEq

/-- Art. 140: si la persona "no cumple lo dispuesto por la administración pública se entenderá como
desistimiento". La administración "no podrá disponer el archivo del procedimiento o la restitución de
la petición a la persona interesada sin haber dispuesto la subsanación". `pedido` es el día en que se
notificó qué completar y `completo`, el día en que se completó. -/
def suerteDeLaIncompleta (cal : COGEP.Calendario) (pedido completo : Option Nat) :
    SuerteDeLaSolicitud :=
  match pedido, completo with
  | none, _ => .archivoProhibido
  | some _, none => .desistida
  | some p, some c =>
    if COGEP.enTermino cal terminoParaSubsanar p c = true then .sigue else .desistida

/-- Sin haber pedido la subsanación, nunca hay desistimiento. -/
theorem sin_pedir_no_hay_desistimiento (cal : COGEP.Calendario) (c : Option Nat) :
    suerteDeLaIncompleta cal none c ≠ .desistida := by
  simp [suerteDeLaIncompleta]

/-- Pedido un lunes, se puede completar hasta el lunes de dos semanas después. -/
example : suerteDeLaIncompleta (COGEP.semanaHabil []) (some 0) (some 14) = .sigue ∧
    suerteDeLaIncompleta (COGEP.semanaHabil []) (some 0) (some 15) = .desistida := by decide

/-- Quien pide algo a la administración tiene el doble de tiempo para completar su escrito que quien
demanda ante un juez (COGEP, Art. 146). -/
theorem subsanar_el_doble_que_en_juicio :
    terminoParaSubsanar = 2 * COGEP.terminoParaCompletarLaDemanda := by decide

/-- Art. 141: las solicitudes de derechos no previstos "o manifiestamente carentes de fundamento" se
pueden inadmitir "en el plazo de diez días contados a partir de su recepción". Los diez días se
cuentan como hábiles (I-2003). -/
def inadmisionValida (cal : COGEP.Calendario) (sinFundamentoManifiesto motivada : Bool)
    (recepcion decision : Nat) : Bool :=
  sinFundamentoManifiesto && motivada &&
    COGEP.enTermino cal 10 recepcion decision

/-- Art. 142: los expedientes se despachan "de acuerdo con el orden cronológico de recepción, salvo
que, por razones justificadas, el titular del órgano altere ese orden". -/
def puedeDespacharseAntes (recepcionPropia recepcionDelOtro : Nat) (razonesJustificadas : Bool) :
    Bool :=
  decide (recepcionPropia ≤ recepcionDelOtro) || razonesJustificadas

/-! ## Arts. 149 a 151: personas interesadas -/

/-- Art. 149: el interés legítimo invocado "no puede ser meramente hipotético, potencial o futuro".
Basta ser la persona destinataria del acto o titular de un derecho. Quien promueve el procedimiento
o comparece con un interés legítimo (números 1, 2 y 3) tiene que mostrar que no es solo hipotético,
potencial o futuro. -/
def esPersonaInteresada (destinataria titularDeUnDerecho invocaInteresLegitimo
    interesSoloHipotetico : Bool) : Bool :=
  destinataria || titularDeUnDerecho || (invocaInteresLegitimo && !interesSoloHipotetico)

/-- Quien promueve el procedimiento por un interés que todavía es hipotético no es parte. -/
example : esPersonaInteresada false false true true = false ∧
    esPersonaInteresada false false true false = true := by decide

/-- Art. 151: la tercera persona afectada se llama "para que ejerza sus derechos en el término de
cinco días". Si no fue llamada, el acto "no tiene efectos con respecto a la persona interesada". -/
def terminoParaElTercero : Nat := 5

def actoSurteEfectosContra (fueLlamada : Bool) : Bool := fueLlamada

/-- Art. 151: no haber sido llamada no le quita "su derecho a impugnarlo". -/
def terceroPuedeImpugnar (_fueLlamada : Bool) : Bool := true

theorem no_llamada_no_afectada_pero_puede_impugnar :
    actoSurteEfectosContra false = false ∧ terceroPuedeImpugnar false = true := ⟨rfl, rfl⟩

/-! ## Arts. 152 a 157: representación -/

/-- Art. 153: la falta de acreditación no impide la actuación, pero su validez depende de que se
acredite "dentro del término de diez días o de un término mayor, cuando las circunstancias del caso
así lo requieran". Las de trámite que no necesitan intervención personal se conservan. -/
def actuacionDelRepresentanteVale (cal : COGEP.Calendario) (terminoMayor : Option Nat)
    (notificacion : Nat) (acreditada : Option Nat) (tramiteSinIntervencionPersonal : Bool) : Bool :=
  tramiteSinIntervencionPersonal ||
    match acreditada with
    | some a => decide (a ≤ notificacion) ||
        COGEP.enTermino cal (max 10 (terminoMayor.getD 10)) notificacion a
    | none => false

/-- El término fijado por la administración no puede bajar de diez días. -/
example : actuacionDelRepresentanteVale (COGEP.semanaHabil []) (some 5) 0 (some 14) false = true ∧
    actuacionDelRepresentanteVale (COGEP.semanaHabil []) none 0 (some 15) false = false ∧
    actuacionDelRepresentanteVale (COGEP.semanaHabil []) (some 15) 0 (some 15) false = true := by
  decide

/-- Los seis casos en que la administración designa representante. -/
inductive CasoSinRepresentante where
  | noIdentificada
  | seOculta
  | residenciaDesconocidaOEnElExtranjero
  | incapacitada
  | noPuedeIntervenir
  | ejercicioRestringido
  deriving Repr, DecidableEq

/-- Art. 155: "A falta de representante, la administración pública designará uno para garantizar la
efectividad del derecho a la tutela administrativa" cuando la persona no pueda ser identificada, se
oculte, "Se desconozca su residencia o se encuentre en el extranjero", esté incapacitada, no pueda
intervenir personalmente o "Tenga la capacidad de ejercicio restringida". -/
def designaRepresentante (yaTiene : Bool) (caso : Option CasoSinRepresentante) : Bool :=
  !yaTiene && caso.isSome

/-- Art. 156: la renuncia "no surte efecto en el procedimiento hasta que tenga constancia la
administración pública de la sustitución formal del mismo, salvo que comparezca personalmente el
interesado fijando nuevo domicilio". -/
def renunciaSurteEfecto (constaLaSustitucion comparecioConNuevoDomicilio : Bool) : Bool :=
  constaLaSustitucion || comparecioConNuevoDomicilio

/-- Art. 157: si varias personas firman una solicitud, se actúa con quien hayan señalado "y, en su
defecto, de oficio, con el interesado que figure en primer término". -/
def conQuienSeActua {α : Type} (senalada : Option α) (firmantes : List α) : Option α :=
  senalada <|> firmantes.head?

example : conQuienSeActua (some "B") ["A", "B"] = some "B" ∧
    conQuienSeActua none ["A", "B"] = some "A" := by decide

end LeyesEcuador.COA
