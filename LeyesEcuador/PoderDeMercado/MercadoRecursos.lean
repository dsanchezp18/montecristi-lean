import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion

/-!
# Recursos, caución y prescripción (LORCPM, Arts. 65 y 67 a 71)

Autor: Daniel Sánchez

Cómo se impugna una resolución de la Superintendencia y cuándo prescribe. Hay apelación ante el
Superintendente en veinte días hábiles, revisión extraordinaria en tres años y acción contenciosa en
noventa días hábiles. La demanda no suspende las medidas, y la multa solo se suspende con una caución
de la mitad.

La ley dice a la vez que el acto no apelado en veinte días "será firme para todos sus efectos" y que
solo se demandan los actos no firmes, en un término de noventa. El módulo da las dos lecturas
(I-3019).

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

open COGEP (Calendario semanaHabil enPlazo enTermino)
open CodigoTributario (Fecha sumarAnios)

/-! ## Arts. 65 y 67: apelación -/

/-- Art. 65: el Superintendente puede revocar sus actos o los de órganos inferiores "de gravamen o
desfavorables, siempre que tal revocación no constituya dispensa o exención no permitida por las
leyes, o sea contraria al principio de igualdad, al interés público o al ordenamiento jurídico." -/
def revocacionDeOficioValida (esActoDesfavorable dispensaNoPermitida contrariaAIgualdadOInteresPublico
    contrariaAlOrdenamiento : Bool) : Bool :=
  esActoDesfavorable && !dispensaNoPermitida && !contrariaAIgualdadOInteresPublico &&
    !contrariaAlOrdenamiento

/-- Art. 67: "El término para la interposición del recurso será de 20 días contados a partir del día
siguiente al de la notificación del acto administrativo recurrido." -/
def apelacionATiempo (cal : Calendario) (notificacion dia : Nat) : Bool :=
  enTermino cal 20 notificacion dia

/-- Art. 67: "Transcurrido dicho término sin haberse interpuesto el recurso, el acto administrativo
será firme para todos sus efectos." -/
def firmePorNoApelar (cal : Calendario) (notificacion hoy : Nat) (apelo : Option Nat) : Bool :=
  let recurrido := match apelo with
    | none => false
    | some dia => apelacionATiempo cal notificacion dia
  !recurrido && decide (notificacion < hoy) && !apelacionATiempo cal notificacion hoy

/-- Notificado un lunes (día 0), se apela hasta el lunes de la quinta semana (día 28). -/
example : apelacionATiempo (semanaHabil []) 0 28 = true ∧
    apelacionATiempo (semanaHabil []) 0 29 = false ∧
    firmePorNoApelar (semanaHabil []) 0 29 none = true := by decide

/-- Quien apela el mismo día de la notificación impide que el acto quede firme. -/
example : apelacionATiempo (semanaHabil []) 0 0 = true ∧
    firmePorNoApelar (semanaHabil []) 0 29 (some 0) = false := by decide

/-- Art. 67: "El plazo máximo para dictar y notificar la resolución será de 60 días calendario." -/
def apelacionResueltaATiempo (interposicion resolucion : Nat) : Bool :=
  enPlazo 60 interposicion resolucion

/-! ## Art. 68: revisión extraordinaria -/

/-- Motivos del Art. 68. -/
inductive MotivoDeRevision where
  | errorMaterialDeHechoODeDerecho
  | pruebasPosteriores
  | viciosDelActo
  | otro
  deriving DecidableEq, Repr

/-- Art. 68: la revisión sirve para "revisar los errores materiales, de hecho o de derecho existentes
en los actos administrativos, aparición de pruebas o elementos posteriores o vicios existentes".
"El plazo para interponer este recurso es de 3 años desde que el acto o resolución recurrida haya
quedado en firme." Y "se interpone sólo contra actos firmes." `firmeza` es `none` si el acto no lo
está. -/
def revisionAdmisible (interesLegitimo : Bool) (motivo : MotivoDeRevision) (firmeza : Option Fecha)
    (hoy : Fecha) : Bool :=
  interesLegitimo && motivo != .otro && match firmeza with
    | none => false
    | some f => f.noDespues hoy && hoy.noDespues (sumarAnios f 3)

example :
    revisionAdmisible true .pruebasPosteriores (some ⟨2023, 6, 1⟩) ⟨2026, 6, 1⟩ = true ∧
      revisionAdmisible true .pruebasPosteriores (some ⟨2023, 6, 1⟩) ⟨2026, 6, 2⟩ = false ∧
      revisionAdmisible true .pruebasPosteriores none ⟨2026, 6, 1⟩ = false := by decide

/-! ## Art. 69: acción contenciosa -/

/-- Art. 69: "El término para interponer este recurso ante la Jurisdicción Contenciosa
Administrativa es de noventa días contados a partir de la notificación del acto recurrido." Y "Para
deducir la acción contenciosa no será necesario agotar la vía administrativa." Se lee sin que la
firmeza por no apelar cierre la demanda (I-3019). -/
def demandaATiempo (cal : Calendario) (notificacion dia : Nat) : Bool :=
  enTermino cal 90 notificacion dia

/-- El término es el mismo que da el COGEP para la acción subjetiva (Art. 306, numeral 1). -/
theorem igual_que_el_cogep (cal : Calendario) (n d : Nat) :
    demandaATiempo cal n d = COGEP.demandaSubjetivaOportuna cal n d := rfl

/-- Se puede demandar el mismo día de la notificación. -/
example : demandaATiempo (semanaHabil []) 0 0 = true := by decide

/-- Art. 69: se impugnan los actos "siempre que no se encuentren firmes". Lectura literal: la
firmeza del Art. 67 cierra también la demanda. -/
def demandaATiempoLecturaLiteral (cal : Calendario) (notificacion dia : Nat) (apelo : Option Nat) :
    Bool :=
  demandaATiempo cal notificacion dia && !firmePorNoApelar cal notificacion dia apelo

/-- Con la lectura literal, a quien no apeló los noventa días se le reducen a veinte. -/
theorem lectura_literal_deja_veinte_dias (cal : Calendario) (n d : Nat) :
    demandaATiempoLecturaLiteral cal n d none = enTermino cal 20 n d := by
  cases h : enTermino cal 20 n d
  · by_cases hnd : n ≤ d
    · have hne : n ≠ d := by
        intro he
        simp [he, enTermino] at h
      have hlt : n < d := by omega
      simp [demandaATiempoLecturaLiteral, firmePorNoApelar, apelacionATiempo, h, hlt]
    · simp [demandaATiempoLecturaLiteral, demandaATiempo, enTermino, hnd]
  · have h90 := COGEP.enTermino_mono_dias cal (show 20 ≤ 90 by decide) h
    simp [demandaATiempoLecturaLiteral, demandaATiempo, firmePorNoApelar, apelacionATiempo, h, h90]

/-- Art. 69: años para pedir la nulidad del acto en el recurso objetivo. -/
def aniosParaLaNulidad : Nat := 3

/-- Art. 69: "El recurso contencioso de nulidad u objetivo se podrá proponer dentro del plazo de tres
años desde la vigencia del acto recurrido." -/
def nulidadATiempo (vigenciaDelActo dia : Fecha) : Bool :=
  vigenciaDelActo.noDespues dia && dia.noDespues (sumarAnios vigenciaDelActo aniosParaLaNulidad)

/-- Los mismos tres años que el COGEP da a la acción objetiva (Art. 306, numeral 2), aunque aquel los
cuenta desde el día siguiente a la expedición. -/
theorem nulidad_tres_anios_como_el_cogep :
    COGEP.tiempoParaDemandar .objetiva = .plazo aniosParaLaNulidad := rfl

/-- La caución que suspende la multa, redondeada hacia arriba al centavo porque es un mínimo
(I-3020). -/
def caucion (multa : Nat) : Nat := (multa * 50 + 99) / 100

/-- La caución nunca baja de la mitad exacta. -/
theorem caucion_cubre_la_mitad (m : Nat) : m ≤ 2 * caucion m := by
  simp only [caucion]
  omega

/-- Lo que la Superintendencia ordenó y el operador demanda. -/
inductive ObjetoDemandado where
  | multa (monto : Nat)
  | medidaPreventiva
  | medidaCorrectiva
  deriving DecidableEq, Repr

/-- Art. 69: "Este recurso contencioso no es suspensivo respecto de las medidas preventivas y medidas
correctivas en ningún caso, salvo la suspensión de la multa económica siempre que el perjudicado o
sancionado rinda caución por el cincuenta por ciento de valor fijado por la autoridad de competencia,
mediante póliza de seguro o garantía bancaria emitida a favor del Tribunal correspondiente." -/
def demandaSuspende (caucionRendida : Nat) (polizaOGarantiaBancaria : Bool) :
    ObjetoDemandado → Bool
  | .multa monto => polizaOGarantiaBancaria && decide (caucion monto ≤ caucionRendida)
  | _ => false

/-- Ninguna caución, por grande que sea, suspende una medida correctiva. -/
theorem medida_correctiva_no_se_suspende (c : Nat) (g : Bool) :
    demandaSuspende c g .medidaCorrectiva = false := rfl

/-- Una multa de US$ 1.000.000 se suspende con US$ 500.000 en garantía bancaria; con un centavo
menos, o en efectivo, no. -/
example : demandaSuspende (usd 500000) true (.multa (usd 1000000)) = true ∧
    demandaSuspende (usd 500000 - 1) true (.multa (usd 1000000)) = false ∧
    demandaSuspende (usd 500000) false (.multa (usd 1000000)) = false := by decide

/-- La caución de esta ley es mayor que la del diez por ciento que el Art. 324 del COGEP pide para
suspender un acto tributario. -/
theorem caucion_mayor_que_la_tributaria (m : Nat) : COGEP.diezPorCientoMinimo m ≤ caucion m := by
  show (m * 10 + 99) / 100 ≤ (m * 50 + 99) / 100
  omega

/-! ## Arts. 70 y 71: prescripción -/

/-- Art. 70: la facultad de iniciar el proceso "prescribe en el plazo de cuatro años, computados
desde el día en que se hubiere tenido conocimiento de la infracción o, en el caso de infracciones
continuadas, desde el que día en que hayan cesado." -/
def inicioDeLaPrescripcion (continuada : Bool) (conocimiento cese : Fecha) : Fecha :=
  if continuada then cese else conocimiento

/-- Años de prescripción. Art. 70: cuatro para iniciar, y "Las sanciones impuestas por el
cometimiento de infracciones prescribirán a los ocho años." Los ocho corren desde que la sanción
queda firme (I-3021). Art. 71: la acción de daños "prescribirá en cinco años contados desde la
ejecutoria de la resolución que impuso la respectiva sanción." -/
def aniosParaIniciar : Nat := 4

/-- Art. 70: años en que prescribe la sanción impuesta. -/
def aniosDeLaSancion : Nat := 8

/-- Art. 71: años de la acción de daños y perjuicios. -/
def aniosDeLaAccionDeDanos : Nat := 5

/-- Art. 70: "La prescripción se interrumpe por cualquier acto de la Administración con conocimiento
formal del interesado tendiente al cumplimiento de la Ley y por los actos realizados por los
interesados con el objeto de asegurar, cumplir o ejecutar las resoluciones correspondientes."

`actos` son esos actos en orden de fecha. Cada uno reinicia la cuenta si llega antes de que la
prescripción se cumpla (I-3021). -/
def inicioTrasInterrupciones (anios : Nat) : Fecha → List Fecha → Fecha
  | inicio, [] => inicio
  | inicio, acto :: resto =>
    if acto.noDespues (sumarAnios inicio anios) then inicioTrasInterrupciones anios acto resto
    else inicio

/-- Si ya prescribió el día `hoy`. El día en que se cumplen los años todavía se puede actuar. -/
def prescrita (anios : Nat) (inicio : Fecha) (actos : List Fecha) (hoy : Fecha) : Bool :=
  !hoy.noDespues (sumarAnios (inicioTrasInterrupciones anios inicio actos) anios)

/-- Un acto posterior a la prescripción no la revive. -/
theorem acto_tardio_no_revive (n : Nat) (inicio acto hoy : Fecha) (resto : List Fecha)
    (h : acto.noDespues (sumarAnios inicio n) = false) :
    prescrita n inicio (acto :: resto) hoy = prescrita n inicio [] hoy := by
  simp [prescrita, inicioTrasInterrupciones, h]

/-- Una infracción conocida el 1 de marzo de 2022 prescribe tras el 1 de marzo de 2026. Un acto
notificado en 2025 reinicia los cuatro años; uno de abril de 2026 llega tarde. -/
example : prescrita aniosParaIniciar ⟨2022, 3, 1⟩ [] ⟨2026, 3, 1⟩ = false ∧
    prescrita aniosParaIniciar ⟨2022, 3, 1⟩ [] ⟨2026, 3, 2⟩ = true ∧
    prescrita aniosParaIniciar ⟨2022, 3, 1⟩ [⟨2025, 7, 1⟩] ⟨2026, 12, 1⟩ = false ∧
    prescrita aniosParaIniciar ⟨2022, 3, 1⟩ [⟨2026, 4, 1⟩] ⟨2026, 12, 1⟩ = true := by decide

/-- Art. 71: quien sufrió el perjuicio tiene cinco años desde la ejecutoria para demandar. La acción
nace de "la resolución que impuso la respectiva sanción": sin ella el plazo no corre. -/
def accionDeDanosPrescrita (ejecutoria : Option Fecha) (hoy : Fecha) : Bool :=
  match ejecutoria with
  | none => false
  | some f => prescrita aniosDeLaAccionDeDanos f [] hoy

end LeyesEcuador.PoderDeMercado
