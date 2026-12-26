import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.COA.CoaActoAdministrativo
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion
import LeyesEcuador.COGEP.Recursos

/-!
# Convalidar, revocar, revisar y aclarar un acto (Código Orgánico Administrativo, Arts. 110 a 118, 132 y 133)

Autor: Daniel Sánchez

Las formas en que la administración corrige sus propios actos: sanar un vicio menor (Arts. 110 a
114), revocar un acto favorable tras declararlo lesivo (Arts. 115 a 117), revocar uno desfavorable
(Art. 118), anular de oficio uno nulo (Art. 132) y aclarar o corregir errores materiales (Art. 133).

Cada una tiene su tiempo. El acto nulo y el desfavorable se pueden dejar sin efecto siempre; el
favorable, solo durante tres años.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha sumarMeses diaSiguiente)

/-! ## Arts. 110, 111 y 113: convalidación declarada -/

/-- Obstáculos del Art. 111 para convalidar. -/
structure ObstaculosParaConvalidar where
  /-- Se impugnó a tiempo en la vía judicial. -/
  impugnadoEnViaJudicial : Bool
  /-- Se convalidó en la vía administrativa antes de esa impugnación. -/
  convalidadoAntes : Bool
  subsanacionImposible : Bool
  vicioDeLaPersonaInteresada : Bool
  perjudicaATercerosOAlInteresGeneral : Bool
  deriving Repr, DecidableEq

/-- Art. 111: no procede la convalidación cuando el acto "Ha sido oportunamente impugnado en la vía
judicial, sin que se haya convalidado previamente en la vía administrativa", "La subsanación del
vicio sea legal o físicamente imposible", "El vicio haya tenido origen en las actuaciones de la
persona interesada" o "La subsanación cause perjuicios a terceros o al interés general". Solo se
convalidan vicios subsanables: según el Art. 105, "El acto administrativo nulo no es
convalidable." -/
def procedeConvalidar (s : SuerteDelActo) (o : ObstaculosParaConvalidar) : Bool :=
  decide (s = .subsanable) && !(o.impugnadoEnViaJudicial && !o.convalidadoAntes) &&
    !o.subsanacionImposible && !o.vicioDeLaPersonaInteresada &&
    !o.perjudicaATercerosOAlInteresGeneral

/-- Un acto con una causal del Art. 105 no se convalida nunca. -/
theorem nulo_no_se_convalida (v : Vicios) (g : Bool) (o : ObstaculosParaConvalidar)
    (h : esNulo v g = true) : procedeConvalidar (suerteDelActo v g) o = false := by
  simp [procedeConvalidar, suerteDelActo, h]

example : procedeConvalidar .subsanable ⟨true, false, false, false, false⟩ = false ∧
    procedeConvalidar .subsanable ⟨true, true, false, false, false⟩ = true := by decide

/-- Art. 110: "La convalidación produce efectos retroactivos desde la fecha en que se expidió el acto
originalmente viciado." Art. 111: si se anula, surte efectos "únicamente desde la fecha de su
declaración". Fecha desde la que manda cada decisión. -/
def efectosDesde (seConvalida : Bool) (expedicion decision : Fecha) : Fecha :=
  if seConvalida then expedicion else efectosDeLaNulidadDesde true false expedicion decision

/-- Con un vicio subsanable, el acto rige entre su expedición y la decisión en los dos casos: si se
convalida, porque se sana desde el origen; si se anula, porque la nulidad no mira atrás. -/
theorem vicio_subsanable_no_borra_el_pasado (expedicion decision : Fecha) :
    efectosDesde true expedicion decision = expedicion ∧
      efectosDesde false expedicion decision = decision := ⟨rfl, rfl⟩

/-- Art. 113: "El decurso de los plazos para la interposición de los recursos administrativos inicia
a partir de la fecha de notificación del acto administrativo con el que se convalida el acto
originalmente viciado." -/
def inicioParaRecurrir (notificacionDelActo : Nat) (notificacionDeLaConvalidacion : Option Nat) :
    Nat :=
  notificacionDeLaConvalidacion.getD notificacionDelActo

/-! ## Art. 114: convalidación por preclusión -/

/-- Los cinco casos del Art. 114, con la fecha de su hecho. -/
inductive Preclusion where
  /-- Número 1: la persona actuó sabiendo el contenido del acto mal notificado, o lo impugnó. -/
  | actuoPeseALaNotificacion (actuacion : Fecha)
  /-- Número 2: se expidió el acto sin que alegara el vicio del procedimiento. -/
  | noAlegoElVicio (expedicion : Fecha)
  /-- Número 3: apeló sin impugnar el vicio. -/
  | apeloSinImpugnarlo (apelacion : Fecha)
  /-- Número 4: el acto causó estado. -/
  | causoEstado (fecha : Fecha)
  /-- Número 5: precluyó el derecho de impugnar. -/
  | precluyo (evento : Fecha)
  deriving Repr, DecidableEq

/-- Art. 114: en los números 1 y 3, "en la fecha de la actuación por parte del interesado"; en el 2,
"en la fecha de expedición del acto administrativo"; en el 4, "en la fecha en que el acto
administrativo haya causado estado"; en el 5, "desde la fecha en que se ha producido el evento
preclusivo". -/
def fechaDeConvalidacion : Preclusion → Fecha
  | .actuoPeseALaNotificacion f | .noAlegoElVicio f | .apeloSinImpugnarlo f | .causoEstado f
  | .precluyo f => f

/-- Art. 114, número 2: la convalidación opera "Siempre que del vicio no se derive la nulidad del
procedimiento administrativo". Las demás no tienen esa condición. -/
def convalidaPorPreclusion (p : Preclusion) (elVicioAnulaElProcedimiento : Bool) : Bool :=
  match p with
  | .noAlegoElVicio _ => !elVicioAnulaElProcedimiento
  | _ => true

/-- Quien impugna un acto mal notificado sana la notificación el mismo día en que impugna, y no
antes: el plazo que corrió hasta entonces no lo perjudica. -/
theorem impugnar_sana_la_notificacion (f : Fecha) (b : Bool) :
    convalidaPorPreclusion (.actuoPeseALaNotificacion f) b = true ∧
      fechaDeConvalidacion (.actuoPeseALaNotificacion f) = f := ⟨rfl, rfl⟩

/-! ## Arts. 115 a 118 y 132: hasta cuándo se puede dejar sin efecto -/

/-- Lo que se quiere dejar sin efecto. -/
inductive ActoADejarSinEfecto where
  /-- Acto que genera derechos, legítimo o con vicios convalidables. -/
  | favorable
  | desfavorable
  | nulo
  deriving Repr, DecidableEq

/-- Art. 116: la lesividad y la revocación "no pueden efectuarse si han transcurrido tres años desde
que se notificó el acto administrativo". Art. 118: el desfavorable se revoca "En cualquier momento".
Art. 132: el nulo puede ser anulado "por la máxima autoridad administrativa, en cualquier momento, a
iniciativa propia o por insinuación de persona interesada". Años; `none` si no hay límite. -/
def aniosParaDejarSinEfecto : ActoADejarSinEfecto → Option Nat
  | .favorable => some 3
  | .desfavorable | .nulo => none

/-- La administración todavía puede actuar el día `hoy`. -/
def puedeDejarseSinEfecto (feriados : List Fecha) (a : ActoADejarSinEfecto)
    (notificacion hoy : Fecha) : Bool :=
  match aniosParaDejarSinEfecto a with
  | some n => hoy.noDespues (ultimoDiaDelPlazoEnAnios feriados notificacion n)
  | none => true

/-- Un permiso notificado el lunes 3 de julio de 2023 puede declararse lesivo hasta el 4 de julio de
2026. Si es nulo, no hay fecha. -/
example : puedeDejarseSinEfecto [] .favorable ⟨2023, 7, 3⟩ ⟨2026, 7, 4⟩ = true ∧
    puedeDejarseSinEfecto [] .favorable ⟨2023, 7, 3⟩ ⟨2026, 7, 5⟩ = false ∧
    puedeDejarseSinEfecto [] .nulo ⟨2023, 7, 3⟩ ⟨2050, 1, 1⟩ = true := by decide

/-- Art. 115: la lesividad la declaran "las máximas autoridades de las respectivas administraciones
públicas" y después la acción va al tribunal; el acto favorable no se revoca sin la "declaración
judicial de lesividad, previa a la revocatoria". -/
def puedeRevocarseElFavorable (feriados : List Fecha) (notificacion hoy : Fecha)
    (declaradaPorLaMaximaAutoridad sentenciaDeLesividad : Bool) : Bool :=
  declaradaPorLaMaximaAutoridad && sentenciaDeLesividad &&
    puedeDejarseSinEfecto feriados .favorable notificacion hoy

/-- La administración no puede quitar por sí sola un derecho que reconoció. -/
theorem sin_sentencia_no_se_revoca (fs : List Fecha) (n hoy : Fecha) (d : Bool) :
    puedeRevocarseElFavorable fs n hoy d false = false := by
  simp [puedeRevocarseElFavorable]

/-- Declarada la lesividad, la demanda tiene su propio término en el COGEP (Art. 306, numeral 4). -/
theorem lesividad_dos_tiempos :
    aniosParaDejarSinEfecto .favorable = some 3 ∧
      COGEP.tiempoParaDemandar .lesividad = .termino 90 := ⟨rfl, rfl⟩

/-- Art. 115: el acto con vicios convalidables "no puede anularse en vía administrativa cuando la
persona interesada o el tercero que resultarían afectadas presentan oposición". Entonces "la
anulación únicamente se efectuará en vía judicial". -/
def anulableEnViaAdministrativa (hayOposicionDeAfectados : Bool) : Bool := !hayOposicionDeAfectados

/-- Art. 118: el desfavorable se revoca "siempre que tal revocatoria no constituya dispensa o
exención no permitida por el ordenamiento jurídico o sea contraria al principio de igualdad, al
interés público o al ordenamiento jurídico". -/
def revocableElDesfavorable (dispensaNoPermitida contraIgualdad contraInteresPublico
    contraOrdenamiento : Bool) : Bool :=
  !dispensaNoPermitida && !contraIgualdad && !contraInteresPublico && !contraOrdenamiento

/-- Art. 132: "El transcurso del plazo de dos meses desde el día siguiente al inicio del
procedimiento de revisión de oficio sin dictarse acto administrativo, produce la caducidad del
procedimiento." Aquí el cómputo empieza al día siguiente, sea o no hábil (I-2009). -/
def finDeLaRevisionDeOficio (inicio : Fecha) : Fecha := sumarMeses (diaSiguiente inicio) 2

/-- El procedimiento de revisión de oficio caducó sin acto. -/
def revisionDeOficioCaducada (inicio hoy : Fecha) (actoDictado : Bool) : Bool :=
  !actoDictado && !hoy.noDespues (finDeLaRevisionDeOficio inicio)

/-- Iniciada el lunes 5 de enero de 2026, vence el 6 de marzo. -/
example : revisionDeOficioCaducada ⟨2026, 1, 5⟩ ⟨2026, 3, 6⟩ false = false ∧
    revisionDeOficioCaducada ⟨2026, 1, 5⟩ ⟨2026, 3, 7⟩ false = true := by decide

/-- La caducidad termina el procedimiento, no la potestad: el acto nulo se puede volver a revisar. -/
theorem caduca_el_procedimiento_no_la_potestad (fs : List Fecha) (n hoy : Fecha) :
    puedeDejarseSinEfecto fs .nulo n hoy = true := rfl

/-! ## Art. 133: aclaración y corrección de errores -/

/-- Art. 133: "Dentro de los tres días siguientes al de la notificación del acto administrativo, la
persona interesada puede solicitar" la aclaración. Se cuentan como hábiles (I-2003). -/
def aclaracionOportuna (cal : COGEP.Calendario) (notificacion pedido : Nat) : Bool :=
  COGEP.enTermino cal 3 notificacion pedido

/-- Notificado el acto un lunes, se puede pedir la aclaración ese mismo día y hasta el jueves. -/
example : aclaracionOportuna (COGEP.semanaHabil []) 0 0 = true ∧
    aclaracionOportuna (COGEP.semanaHabil []) 0 3 = true ∧
    aclaracionOportuna (COGEP.semanaHabil []) 0 4 = false := by decide

/-- Art. 133: el órgano "debe decidir lo que corresponde, en un término de tres días". -/
def terminoParaAclarar : Nat := 3

/-- Art. 133: la solicitud "no interrumpe la tramitación del procedimiento, ni los plazos para la
interposición de los recursos". Día desde el que corre el recurso, haya o no aclaración. -/
def inicioDelRecursoTrasAclarar (notificacion : Nat) (_aclaracion : Option Nat) : Nat :=
  notificacion

/-- En juicio, pedir aclaración corre el inicio del término para recurrir (COGEP, Art. 255); ante la
administración, no. Quien espera la aclaración puede perder el recurso. -/
theorem aclarar_no_corre_el_plazo (notificacion aclaracion : Nat) (h : notificacion < aclaracion) :
    inicioDelRecursoTrasAclarar notificacion (some aclaracion) <
      COGEP.inicioDelTerminoParaRecurrir notificacion (some aclaracion) := h

end LeyesEcuador.COA
