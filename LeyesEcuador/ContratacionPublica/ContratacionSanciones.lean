import LeyesEcuador.ContratacionPublica.ContratacionComplementarios
import LeyesEcuador.ContratacionPublica.ContratacionTerminacion
import LeyesEcuador.Constitucion.FuncionJudicial

/-!
# Responsabilidades, reclamos, controversias y sanciones (LOSNCP, Arts. 111 a 115 y 117 a 121)

Autor: Daniel Sánchez

Qué arriesga el consultor cuyos estudios fallan, el servidor que retiene un pago y el proveedor que
comete una infracción, y en qué términos se reclama ante el SERCOP.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino semanaHabil)
open CodigoCivil

/-! ## Arts. 111 y 113: incumplidos y consultores -/

/-- Art. 111: incumplidos y quienes se negaron a firmar son "suspendidos en el RUP por cinco (5) y tres (3)
años, respectivamente." Son los mismos tiempos del Art. 20. -/
theorem registro_de_incumplimientos_igual_al_articulo_20 :
    duracionDeLaSuspension .contratistaIncumplido = .anios 5 ∧
      duracionDeLaSuspension .adjudicatarioFallido = .anios 3 := ⟨rfl, rfl⟩

/-- Art. 113: la responsabilidad de los consultores "prescribe en el plazo de cinco años, contados a partir de
la recepción definitiva de los estudios." -/
def responsabilidadDelConsultorVigente (recepcionDefinitiva reclamo : Fecha) : Bool :=
  decide (reclamo.ordinal ≤ (finPlazoAnios recepcionDefinitiva 5).ordinal)

example : responsabilidadDelConsultorVigente ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ = true ∧
    responsabilidadDelConsultorVigente ⟨2024, 2, 29⟩ ⟨2029, 3, 1⟩ = false := by decide

/-- Diferencia entre dos montos, sin signo. -/
def distancia (a b : Nat) : Nat := (a - b) + (b - a)

/-- Art. 113: se suspende al consultor si el precio de la obra "sufriere una variación superior al treinta y
cinco por ciento (35%) del valor del contrato de obra, por causas imputables a los estudios." Y "se
considerará el presupuesto referencial y los rubros a ejecutar según el estudio, frente al precio final de
la obra sin reajuste de precio." La variación cuenta hacia arriba y hacia abajo (I-2123). -/
def estudiosFallidos (contrato presupuestoReferencial precioFinalSinReajuste : Centavos)
    (causaImputableALosEstudios : Bool) : Bool :=
  decide (35 * contrato < 100 * distancia precioFinalSinReajuste presupuestoReferencial) &&
    causaImputableALosEstudios

/-- Consecuencia para el autor de los estudios. -/
inductive ConsecuenciaDelEstudio where
  | ninguna
  /-- Consultor: suspensión en el RUP. -/
  | suspensionEnElRUP (anios : Nat)
  /-- Servidor de la entidad: destitución, previo sumario. -/
  | destitucion
  deriving Repr, DecidableEq

/-- Art. 113: el consultor queda "suspendido del RUP por el plazo de cinco (5) años" por dos caminos: si sus
estudios causaron "perjuicios técnicos o económicos en la ejecución de los contratos, establecidos por la
vía judicial o arbitral", o si la obra varió más del 35 %. A los servidores de la entidad solo les alcanza
el segundo, "con la destitución sin derecho a indemnización, previo el sumario administrativo
respectivo". -/
def consecuenciaPorEstudios (fallidos perjuiciosEstablecidosEnJuicio losHizoUnServidor : Bool) :
    ConsecuenciaDelEstudio :=
  if losHizoUnServidor then (if fallidos then .destitucion else .ninguna)
  else if fallidos || perjuiciosEstablecidosEnJuicio then .suspensionEnElRUP 5
  else .ninguna

example : consecuenciaPorEstudios false true false = .suspensionEnElRUP 5 ∧
    consecuenciaPorEstudios false true true = .ninguna := by decide

/-- El 35 % del Art. 113 es el tope excepcional del Art. 101. Si la obra se contrató por el presupuesto
referencial y sus aumentos caben en ese tope, los estudios no se tienen por fallidos. -/
theorem aumentos_permitidos_no_hacen_fallido (contrato : Nat) (a : Aumentos) (e i causa : Bool)
    (h : aumentosDeObraExcepcionales contrato a e i = true) :
    estudiosFallidos contrato contrato (contrato + a.total) causa = false := by
  simp only [aumentosDeObraExcepcionales, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht := h.2
  have hd : distancia (contrato + a.total) contrato = a.total := by
    simp only [distancia]
    omega
  have : ¬ 35 * contrato < 100 * a.total := by omega
  simp [estudiosFallidos, hd, this]

/-! ## Art. 114: retención indebida de pagos -/

/-- Art. 114: los pagos se hacen "en el plazo máximo de dos (2) meses, una vez cumplida la condición de pago
establecida en el contrato respectivo." -/
def pagoDentroDelPlazo (condicionCumplida pago : Fecha) : Bool :=
  decide (pago.ordinal ≤ (finPlazoMeses condicionCumplida 2).ordinal)

example : pagoDentroDelPlazo ⟨2026, 12, 31⟩ ⟨2027, 2, 28⟩ = true ∧
    pagoDentroDelPlazo ⟨2026, 12, 31⟩ ⟨2027, 3, 1⟩ = false := by decide

/-- Cumplida la condición de pago el 1 de diciembre, el 2 de diciembre la entidad todavía no está en mora
(Art. 109), aunque el contrato no tenga anticipo. Lo está desde el 2 de febrero. -/
example : entidadEnMora 0 0 1 (!pagoDentroDelPlazo ⟨2026, 12, 1⟩ ⟨2026, 12, 2⟩) = false ∧
    entidadEnMora 0 0 1 (!pagoDentroDelPlazo ⟨2026, 12, 1⟩ ⟨2027, 2, 2⟩) = true := by decide

/-- Art. 114: el servidor que retiene o retarda indebidamente un pago es destituido y paga "una multa no menor
de diez (10) salarios básicos unificados, que podrá llegar al diez (10%) por ciento del valor indebidamente
retenido". Si el 10 % no alcanza los diez salarios, manda el mínimo (I-2124). -/
def multaPorRetencionAdmisible (salarioBasico valorRetenido multa : Nat) : Bool :=
  decide (10 * salarioBasico ≤ multa) &&
    (decide (100 * multa ≤ 10 * valorRetenido) || decide (multa = 10 * salarioBasico))

/-- Si lo retenido no pasa de cien salarios básicos, solo hay una multa posible: diez salarios. Quien retiene
poco puede pagar más de lo que retuvo. -/
theorem retencion_pequena_multa_unica (s v m : Nat) (h : v ≤ 100 * s) :
    multaPorRetencionAdmisible s v m = true ↔ m = 10 * s := by
  simp only [multaPorRetencionAdmisible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Con un salario básico de US$ 500: retener US$ 3 000 cuesta US$ 5 000; retener US$ 200 000 cuesta entre
US$ 5 000 y US$ 20 000. -/
example : multaPorRetencionAdmisible (usd 500) (usd 3000) (usd 5000) = true ∧
    multaPorRetencionAdmisible (usd 500) (usd 200000) (usd 20000) = true ∧
    multaPorRetencionAdmisible (usd 500) (usd 200000) (usd 20001) = false ∧
    multaPorRetencionAdmisible (usd 500) (usd 200000) (usd 4999) = false := by decide

/-! ## Art. 112: invitaciones pagadas por el oferente -/

/-- Art. 112: es causa de destitución "aceptar invitaciones, viajes de observación, giras promocionales,
atenciones sociales", "o cualquier otro tipo de evento solventado por el oferente o contratante, para sí,
para miembros de su familia o terceros a nombre del servidor público". Hace falta el debido proceso. -/
def destitucionPorInvitacion (eventoPagadoPorElOferente aceptadoParaSiFamiliaOTerceros debidoProceso :
    Bool) : Bool :=
  eventoPagadoPorElOferente && aceptadoParaSiFamiliaOTerceros && debidoProceso

/-- Art. 112: esos costos no entran al presupuesto referencial ni al precio; se exceptúan "los eventos de
transferencia de conocimiento que sea en fábrica o para eventos de alta especialidad tecnológica", y "los
costos de estas actividades los cubrirá la entidad contratante". -/
def costoDeEventoAdmitido (enFabricaOAltaEspecialidad previstoEnElReglamento : Bool) : Bool :=
  enFabricaOAltaEspecialidad && previstoEnElReglamento

/-! ## Art. 115: reclamos -/

/-- Art. 115: el derecho a reclamar precluye "una vez transcurrido el término de tres (3) días después de
concluida cada etapa del procedimiento de contratación pública." También se puede reclamar durante la
etapa. -/
def puedeReclamar (cal : Calendario) (finDeLaEtapa reclamo : Nat) (tieneInteresDirecto : Bool) : Bool :=
  tieneInteresDirecto && (decide (reclamo ≤ finDeLaEtapa) || enTermino cal 3 finDeLaEtapa reclamo)

/-- Etapa terminada un viernes (día 4): se reclama hasta el miércoles (día 9). -/
example : puedeReclamar (semanaHabil []) 4 9 true = true ∧
    puedeReclamar (semanaHabil []) 4 10 true = false := by decide

/-- Pasos del reclamo ante el SERCOP (Art. 115). -/
inductive PasoDelReclamo where
  /-- El SERCOP avisa a la máxima autoridad de la entidad. -/
  | notificacionALaEntidad
  /-- La entidad presenta pruebas de descargo. -/
  | descargoDeLaEntidad
  | pronunciamientoDelSERCOP
  deriving Repr, DecidableEq

/-- Art. 115: el SERCOP notifica a la entidad "en el término máximo de siete (7) días"; ella responde "en el
término de siete (7) días"; y "el SERCOP tendrá el término máximo de quince (15) días para
pronunciarse." -/
def terminoDelPaso : PasoDelReclamo → Nat
  | .notificacionALaEntidad => 7
  | .descargoDeLaEntidad => 7
  | .pronunciamientoDelSERCOP => 15

def pasoATiempo (cal : Calendario) (p : PasoDelReclamo) (desde hoy : Nat) : Bool :=
  enTermino cal (terminoDelPaso p) desde hoy

/-- Dar el paso el mismo día en que empieza su término es darlo a tiempo. -/
example : pasoATiempo (semanaHabil []) .descargoDeLaEntidad 0 0 = true := by decide

/-! ## Arts. 117 y 118: controversias -/

/-- Art. 117: las partes "podrán utilizar los procesos de mediación y arbitraje en derecho", según la cláusula
compromisoria. Se usa la regla del Art. 190 de la Constitución, que además pide el pronunciamiento favorable
de la Procuraduría; esta Ley no lo repite. -/
def arbitrajeEnElContrato (clausulaCompromisoria : Bool) (clase : Constitucion.ClaseDeArbitraje)
    (pronunciamientoFavorable : Bool) : Bool :=
  clausulaCompromisoria && Constitucion.arbitrajeProcede true true clase pronunciamientoFavorable

/-- El arbitraje en equidad no cabe en ningún contrato público. -/
theorem sin_arbitraje_en_equidad (c p : Bool) : arbitrajeEnElContrato c .enEquidad p = false := by
  simp [arbitrajeEnElContrato, Constitucion.contratacion_publica_sin_equidad]

/-- Art. 117: "En el caso de obras, se podrá utilizar las juntas de resolución de disputas". -/
def cabeJuntaDeDisputas (objeto : Objeto) : Bool := objeto == .obra

/-- Quién resuelve cuando no se arregló en la ejecución. -/
inductive Sede where
  | mediacionOArbitraje
  | tribunalContenciosoAdministrativo
  deriving Repr, DecidableEq

/-- Art. 118: si las partes no acuerdan someterse a mediación o arbitraje, "el proceso se lo ventilará ante
los Tribunales Distritales de lo Contencioso Administrativo." -/
def sedeDeLaControversia (acuerdanMediacionOArbitraje : Bool) : Sede :=
  if acuerdanMediacionOArbitraje then .mediacionOArbitraje else .tribunalContenciosoAdministrativo

/-! ## Arts. 119 a 121: infracciones y sanciones -/

/-- Infracciones del proveedor (Art. 119, letras a a d). -/
inductive Infraccion where
  | informacionFalsaODeclaracionErronea
  | usoIndebidoDelPortal
  | vinculacionConSuspendido
  | deshonestidadEnLaCertificacion
  deriving Repr, DecidableEq

/-- Art. 119, letra a: la información falsa o errónea se sanciona "aún si la conducta fue culposa". La letra c
pide la finalidad de beneficiar a la persona suspendida. De las otras el texto no dice si basta la culpa:
aquí se pide dolo (I-2125). -/
def esSancionable (i : Infraccion) (dolo culpa : Bool) : Bool :=
  match i with
  | .informacionFalsaODeclaracionErronea => dolo || culpa
  | _ => dolo

/-- Una infracción cometida, con su sanción si ya la tuvo. -/
structure InfraccionCometida where
  conducta : Infraccion
  fecha : Fecha
  sancionadaEl : Option Fecha
  deriving Repr, DecidableEq

/-- Art. 120: la reincidencia es "la reiteración en el cometimiento de una conducta tipificada y previamente
sancionada", si "es cometida dentro de los tres (3) años posteriores a la primera infracción sancionada." Se
exige la misma conducta, y los tres años corren desde que se cometió la primera (I-2126). -/
def esReincidencia (primera nueva : InfraccionCometida) : Bool :=
  match primera.sancionadaEl with
  | none => false
  | some s => decide (primera.conducta = nueva.conducta) && decide (s.ordinal < nueva.fecha.ordinal) &&
      decide (nueva.fecha.ordinal ≤ (finPlazoAnios primera.fecha 3).ordinal)

/-- Cuanto más tarda la primera sanción, menos tiempo queda para que haya reincidencia. -/
example :
    esReincidencia ⟨.usoIndebidoDelPortal, ⟨2026, 1, 10⟩, some ⟨2028, 12, 1⟩⟩
      ⟨.usoIndebidoDelPortal, ⟨2029, 1, 10⟩, none⟩ = true ∧
    esReincidencia ⟨.usoIndebidoDelPortal, ⟨2026, 1, 10⟩, some ⟨2028, 12, 1⟩⟩
      ⟨.usoIndebidoDelPortal, ⟨2029, 1, 11⟩, none⟩ = false ∧
    esReincidencia ⟨.usoIndebidoDelPortal, ⟨2026, 1, 10⟩, some ⟨2026, 6, 1⟩⟩
      ⟨.vinculacionConSuspendido, ⟨2026, 9, 1⟩, none⟩ = false := by decide

/-- Art. 120: suspensión en el RUP "por un plazo entre sesenta (60) y ciento ochenta (180) días calendario" y,
con reincidencia, "de entre ciento ochenta y un (181) y trescientos sesenta (360) días calendario." -/
def suspensionAdmisible (reincidente : Bool) (dias : Nat) : Bool :=
  if reincidente then decide (181 ≤ dias) && decide (dias ≤ 360)
  else decide (60 ≤ dias) && decide (dias ≤ 180)

/-- Los dos rangos no se tocan ni dejan días en medio: de 60 a 360, cada duración corresponde a uno solo. -/
theorem rangos_contiguos (d : Nat) (h1 : 60 ≤ d) (h2 : d ≤ 360) :
    suspensionAdmisible true d = !suspensionAdmisible false d := by
  by_cases h : d ≤ 180
  · have : ¬ 181 ≤ d := by omega
    simp [suspensionAdmisible, h, h1, this]
  · have : 181 ≤ d := by omega
    simp [suspensionAdmisible, h, h2, this]

/-- Art. 120: la suspensión "no impide al contratista continuar ejecutando los contratos o convenios
corporativos que se hayan suscrito con anterioridad a la declaratoria, ni a suscribir los contratos
complementarios" de ellos. -/
def puedeSeguirEjecutando (suscripcionDelContrato declaratoria : Nat) : Bool :=
  decide (suscripcionDelContrato < declaratoria)

/-- Art. 121: se notifica al proveedor para que, "en el término de diez días, justifique los hechos
producidos". -/
def descargoATiempo (cal : Calendario) (notificacion descargo : Nat) : Bool :=
  enTermino cal 10 notificacion descargo

/-- Art. 121: "Vencido el término previsto", el SERCOP "resolverá lo que corresponda en el término de diez
días". `finDelDescargo` es el último día del término del proveedor, haya respondido o no: ese día todavía
puede justificarse, y la resolución solo cabe desde el siguiente. -/
def resolucionSancionatoriaATiempo (cal : Calendario) (finDelDescargo resolucion : Nat) : Bool :=
  decide (finDelDescargo < resolucion) && enTermino cal 10 finDelDescargo resolucion

/-- Notificación del lunes 0: el descargo llega hasta el lunes 14 y la resolución hasta el lunes 28. -/
example : descargoATiempo (semanaHabil []) 0 14 = true ∧ descargoATiempo (semanaHabil []) 0 15 = false ∧
    resolucionSancionatoriaATiempo (semanaHabil []) 14 28 = true ∧
    resolucionSancionatoriaATiempo (semanaHabil []) 14 29 = false := by decide

/-- El descargo del mismo día de la notificación vale; la resolución del último día del descargo, no. -/
example : descargoATiempo (semanaHabil []) 0 0 = true ∧
    resolucionSancionatoriaATiempo (semanaHabil []) 14 14 = false ∧
    resolucionSancionatoriaATiempo (semanaHabil []) 14 15 = true := by decide

end LeyesEcuador.ContratacionPublica
