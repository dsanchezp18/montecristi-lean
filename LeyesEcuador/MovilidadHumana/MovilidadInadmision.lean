import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.COIP.COIPAgravantesOportunidad
import LeyesEcuador.MovilidadHumana.MovilidadRetornados

/-!
# Inadmisión (Ley Orgánica de Movilidad Humana, Arts. 136A a 140)

Autor: Daniel Sánchez

Las dieciséis causales para negar la entrada a una persona extranjera, cuáles llevan audiencia y cuáles un retorno
inmediato, los plazos del procedimiento y cuánto dura la prohibición de volver.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que cambió los Arts. 136A, 137, 138 y 140 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Art. 137: causales -/

/-- Las dieciséis causales del Art. 137, en su orden. -/
inductive CausalDeInadmision where
  | documentoInexacto | documentoDestruido | prohibicionPorDeportacionOInadmision | expulsionSinCumplir
  | sinDocumentoDeViaje | sinVisaOCondicion | amenaza | evadeFiltrosDeIngreso | obstruyeElControl | sinVacunacion
  | multaImpaga | sinDiasDisponibles | noComparecioADeportacion | evadioFiltrosDeSalida
  | salioTrasElPlazoVoluntario | sinBoletoDeRetorno
  deriving DecidableEq, Repr

/-- El numeral de cada causal. -/
def CausalDeInadmision.numeral : CausalDeInadmision → Nat
  | .documentoInexacto => 1 | .documentoDestruido => 2 | .prohibicionPorDeportacionOInadmision => 3
  | .expulsionSinCumplir => 4 | .sinDocumentoDeViaje => 5 | .sinVisaOCondicion => 6 | .amenaza => 7
  | .evadeFiltrosDeIngreso => 8 | .obstruyeElControl => 9 | .sinVacunacion => 10 | .multaImpaga => 11
  | .sinDiasDisponibles => 12 | .noComparecioADeportacion => 13 | .evadioFiltrosDeSalida => 14
  | .salioTrasElPlazoVoluntario => 15 | .sinBoletoDeRetorno => 16

/-- Quién llega al control migratorio. -/
structure PersonaEnControl where
  ninoOAdolescente : Bool := false
  solicitaProteccionInternacional : Bool := false
  /-- Tiene una visa de residencia temporal o permanente válida y vigente. -/
  residenciaVigente : Bool := false
  deriving DecidableEq, Repr

/-- Si la causal se puede aplicar a esa persona.

Art. 137: "No podrán iniciarse procesos de inadmisión contra niños, niñas y adolescentes". Art. 137: "No serán aplicables
las causales de inadmisión a las personas solicitantes de protección internacional". Numeral 14: la evasión de los
filtros de salida no impide entrar a "las personas extranjeras que cuenten con una visa de residencia temporal o
permanente", que pagan una multa. -/
def causalAplicable (p : PersonaEnControl) (c : CausalDeInadmision) : Bool :=
  !p.ninoOAdolescente && !p.solicitaProteccionInternacional && !(c == .evadioFiltrosDeSalida && p.residenciaVigente)

/-- Ninguna causal, ni la amenaza, inadmite a quien pide protección internacional. -/
theorem solicitante_no_se_inadmite (p : PersonaEnControl) (c : CausalDeInadmision)
    (h : p.solicitaProteccionInternacional = true) : causalAplicable p c = false := by
  simp [causalAplicable, h]

/-- La residencia vigente solo protege de la causal 14. -/
theorem residente_exceptuado_solo_en_14 (c : CausalDeInadmision) :
    causalAplicable { residenciaVigente := true } c = decide (c.numeral ≠ 14) := by
  cases c <;> decide

/-! ## Arts. 137, 138 y 140: audiencia o retorno inmediato -/

/-- Art. 138: el procedimiento con audiencia es para los casos "por motivo de las causales 1 y 7 del articulo 137 de esta
Ley". En las demás, el Art. 137 dispone "el retorno automático de la persona inadmitida, sin la necesidad de realizar una
audiencia ni acogerse al procedimiento dispuesto en particular por esta Ley". -/
def llevaAudiencia (c : CausalDeInadmision) : Bool := c.numeral == 1 || c.numeral == 7

/-- Días que la persona inadmitida no puede volver. Art. 140: "queda prohibida de ingresar" al país "por un lapso de dos
años, exceptuando de esta prohibición las causales contempladas en los numerales 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14,
15 y 16".

Art. 140: "En el caso del numeral 4 del referido articulo se estará a lo previsto en la ley penal." Son los diez años del Art. 61
del Código Orgánico Integral Penal, que vuelven a contarse enteros cuando a la persona expulsada se la sorprende en la
frontera. -/
def diasSinVolver (c : CausalDeInadmision) : Nat :=
  if c == .expulsionSinCumplir then COIP.prohibicionRetorno
  else if [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16].contains c.numeral then 0 else diasDeAnios 2

/-- Las dos listas de la ley encajan: fuera de la causal 4, que sigue la ley penal, hay prohibición de volver exactamente en las
causales que llevan audiencia. -/
theorem prohibicion_solo_con_audiencia (c : CausalDeInadmision) (h : c ≠ .expulsionSinCumplir) :
    decide (0 < diasSinVolver c) = llevaAudiencia c := by
  cases c <;> first | contradiction | decide

/-- La causal 4 es la excepción: retorno inmediato, sin audiencia, y diez años sin poder volver. -/
example : llevaAudiencia .expulsionSinCumplir = false ∧ diasSinVolver .expulsionSinCumplir = diasDeAnios 10 := by decide

/-- Art. 137: quien fue devuelta de inmediato "podrá, con posterioridad, ingresar al país una vez que haya subsanado la
causal de inadmisión". En las causales 1 y 7 hay que esperar los dos años, y en la 4, los diez de la ley penal: esa causal solo se
subsana con el tiempo. -/
def puedeVolver (c : CausalDeInadmision) (diasDesdeLaInadmision : Nat) (subsanada : Bool) : Bool :=
  if llevaAudiencia c || c == .expulsionSinCumplir then decide (diasSinVolver c ≤ diasDesdeLaInadmision) else subsanada

/-- Un documento destruido (causal 2) permite volver en cuanto se consigue otro; uno inexacto (causal 1), a los dos años. -/
example : puedeVolver .documentoDestruido 1 true = true ∧ puedeVolver .documentoInexacto 729 true = false ∧
    puedeVolver .documentoInexacto 730 true = true := by decide

/-- La persona expulsada que intenta volver antes de tiempo espera diez años. -/
example : puedeVolver .expulsionSinCumplir 1 true = false ∧ puedeVolver .expulsionSinCumplir 3649 true = false ∧
    puedeVolver .expulsionSinCumplir 3650 false = true := by decide

/-- Cuándo se subsana la causal 11. Art. 137, numeral 11: rige "mientras no cumpla con el pago de la sanción pecuniaria
impuesta". Quienes no cambiaron a tiempo su condición o se pasaron de su tiempo de turista entran si pagan la multa "siempre
que obtengan una visa consular o mantengan tiempo disponible para su permanencia". -/
def causal11Subsanada (multaPagada excedioSuCondicion visaConsular tiempoDisponible : Bool) : Bool :=
  multaPagada && (!excedioSuCondicion || visaConsular || tiempoDisponible)

/-- Pagar no siempre basta: el turista excedido necesita además una visa o días disponibles. -/
example : causal11Subsanada true true false false = false ∧ causal11Subsanada true false false false = true := by decide

/-! ## Arts. 136A y 138A: tiempo en la zona de inadmisión -/

/-- Art. 136A, literal a): "Ninguna persona podrá permanecer en zonas de inadmisión por más de veinticuatro" horas
"consecutivas". -/
def permanenciaEnZonaValida (horas : Nat) : Bool := decide (horas ≤ 24)

/-- Lo que permitiría el Art. 138A leído solo: quien ya fue inadmitida "permanecerá en la zona de inadmisión hasta la
ejecución efectiva de la resolución dictada", sin "exceder el tiempo máximo previsto para la ejecución de la inadmisión",
que son cuatro meses (Art. 138B). Meses de 30 días (I-3101). -/
def horasSegunArt138A : Nat := 4 * 30 * 24

/-- Los dos artículos chocan: uno permite 24 horas y el otro hasta 2.880. El modelo aplica la garantía del Art. 136A
(I-3120). -/
theorem choque_zona_de_inadmision :
    permanenciaEnZonaValida horasSegunArt138A = false ∧ horasSegunArt138A = 120 * 24 := by decide

/-! ## Arts. 138 y 138B: plazos del procedimiento -/

/-- Art. 138: "Superado el plazo de 24 horas y de no haberse resuelto la inadmisión" o si no se ejecutó en ese lapso "por
causas imputables a la autoridad de migración o las empresas de transporte, la autoridad migratoria deberá permitir el
ingreso de la persona extranjera al territorio nacional, sin que esto implique un ingreso regular". -/
def debePermitirIngreso (horasDesdeElInforme : Nat) (resuelta ejecutada demoraDeLaAutoridadOTransporte : Bool) : Bool :=
  decide (24 < horasDesdeElInforme) && (!resuelta || (!ejecutada && demoraDeLaAutoridadOTransporte))

/-- Pasadas las 24 horas sin resolución, la persona entra, pero su ingreso no es regular; con la resolución dictada y sin
demora de la autoridad o del transporte, no entra. -/
example : debePermitirIngreso 25 false false false = true ∧ debePermitirIngreso 24 false false false = false ∧
    debePermitirIngreso 25 true false false = false := by decide

/-- Art. 138: la autoridad "debe resolver la inadmisión y notificar su resolución en el término máximo de 10 días contados
desde la fecha de arribo de la persona extranjera". Días hábiles; puede resolver el mismo día del arribo. -/
def resolucionATiempo (cal : COGEP.Calendario) (diaDeArribo diaDeNotificacion : Nat) : Bool :=
  COGEP.enTermino cal 10 diaDeArribo diaDeNotificacion

/-- Art. 138: concluido el término, si la autoridad no se manifiesta "en el plazo de dos meses", "caducará su potestad para
ordenar la inadmisión y deberá ordenar inmediatamente el archivo del expediente". Días desde que terminó el término; dos
meses son 60 días (I-3101). -/
def caducoLaPotestad (diasDesdeElFinDelTermino : Nat) (seManifesto : Bool) : Bool :=
  !seManifesto && decide (60 < diasDesdeElFinDelTermino)

/-- Llegada un lunes (día 0): se resuelve a tiempo hasta el lunes de dos semanas después (día 14). -/
example : resolucionATiempo (COGEP.semanaHabil []) 0 0 = true ∧ resolucionATiempo (COGEP.semanaHabil []) 0 14 = true ∧
    resolucionATiempo (COGEP.semanaHabil []) 0 15 = false := by decide

/-- Qué pasa con una resolución de inadmisión firme que no se ejecuta. -/
inductive DestinoDeLaResolucion where
  | porEjecutar
  | prescrita
  | deportacion
  deriving DecidableEq, Repr

/-- Art. 138B: las resoluciones "se ejecutarán en el plazo máximo de cuatro" meses. Después, "por razones no atribuibles a
la persona inadmitida, la inadmisión prescribirá" y se registra su ingreso regular. Si no se pudo ejecutar "por razones
atribuibles a la persona inadmitida, la autoridad de control migratorio" inicia la deportación. Cuatro meses son 120 días
(I-3101). -/
def destinoDeLaInadmision (diasDesdeLaFirmeza : Nat) (atribuibleALaPersona : Bool) : DestinoDeLaResolucion :=
  if atribuibleALaPersona then .deportacion
  else if 120 < diasDesdeLaFirmeza then .prescrita
  else .porEjecutar

example : destinoDeLaInadmision 120 false = .porEjecutar ∧ destinoDeLaInadmision 121 false = .prescrita ∧
    destinoDeLaInadmision 5 true = .deportacion := by decide

/-- El ingreso que da la caducidad o la prescripción es regular (Arts. 138 y 138B); el que da el paso de las 24 horas, no
(Art. 138). -/
inductive OrigenDelIngreso where
  | veinticuatroHoras
  | caducidad
  | prescripcion
  deriving DecidableEq, Repr

/-- Art. 138: con la caducidad se registra "el ingreso regular de la persona extranjera con la condición migratoria que le
hubiese correspondido previamente a iniciar el procedimiento de inadmisión". -/
def ingresoRegular : OrigenDelIngreso → Bool
  | .veinticuatroHoras => false
  | .caducidad | .prescripcion => true

/-- Garantía económica que puede pedirse antes de resolver. Art. 138: "el pago, en garantía, de una remuneración básica
unificada". -/
def garantiaEconomica (remuneracionBasica : Nat) : Nat := remuneracionBasica

end LeyesEcuador.MovilidadHumana
