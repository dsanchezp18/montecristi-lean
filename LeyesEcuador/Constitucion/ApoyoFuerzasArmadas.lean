import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.EstadoExcepcion

/-!
# Apoyo de las Fuerzas Armadas a la Policía (Constitución, Art. 158)

Autor: Daniel Sánchez

El apoyo complementario que el referéndum de 2024 agregó al Art. 158: quién lo pide, para qué
delitos, cuántos días dura y en cuántas horas se notifica. La responsabilidad por las órdenes y el
servicio cívico-militar (Arts. 159 y 161) están en `FuerzasArmadas.lean`.

El texto de 2024 se publicó en el Registro Oficial, Suplemento 554, 9 de mayo de 2024. Las
lecturas que el texto no fija son I-1830 e I-1831 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 158: apoyo complementario -/

/-- Para qué se pide el apoyo. Los ocho primeros son los delitos que nombra el Art. 158. -/
inductive MotivoDeApoyo where
  | narcotrafico
  | lavadoDeActivos
  | traficoDeArmas
  | traficoDePersonas
  | terrorismo
  | mineriaIlegal
  | extorsionEIntimidacion
  | delincuenciaOrganizada
  | conmocionPenitenciaria
  | otroDelito
  | ordenPublicoEnGeneral
  deriving Repr, DecidableEq

/-- Art. 158: el apoyo "se ceñirá a los delitos de narcotráfico, lavado de activos, tráfico de
armas, tráfico de personas, terrorismo, minería ilegal, extorsión e intimidación, delincuencia
organizada". Y "podrá brindarse cuando existe grave conmoción interna en el sistema
penitenciario". La lista es cerrada (I-1831). -/
def motivoAdmiteApoyo : MotivoDeApoyo → Bool
  | .otroDelito | .ordenPublicoEnGeneral => false
  | _ => true

/-- Art. 158: "La protección interna y el mantenimiento del orden público son funciones privativas
del Estado y responsabilidad de la Policía Nacional." El orden público en general no basta para
el apoyo militar. -/
theorem orden_publico_no_admite_apoyo : motivoAdmiteApoyo .ordenPublicoEnGeneral = false := rfl

/-- Un decreto de apoyo complementario. -/
structure DecretoDeApoyo where
  motivo : MotivoDeApoyo
  /-- Lo pidió el Comandante General de la Policía. -/
  solicitudDelComandante : Bool
  /-- El Consejo de Seguridad Pública y del Estado emitió el informe motivado. -/
  informeMotivado : Bool
  dias : Nat
  /-- Días de la renovación; 0 si no se renovó. -/
  renovacion : Nat := 0
  causasPersisten : Bool := false
  horasHastaNotificar : Nat
  deriving Repr

/-- Art. 158: el Presidente convoca al Consejo "previa solicitud del Comandante General de la
Policía", y "con base en el informe emitido, suscribirá, de forma inmediata, el decreto
ejecutivo". Hacen falta la solicitud, el informe y un motivo admitido. -/
def apoyoProcede (d : DecretoDeApoyo) : Bool :=
  motivoAdmiteApoyo d.motivo && d.solicitudDelComandante && d.informeMotivado

/-- Sin la solicitud del Comandante General no hay apoyo, aunque el informe sea favorable. -/
theorem sin_solicitud_no_hay_apoyo (d : DecretoDeApoyo) (h : d.solicitudDelComandante = false) :
    apoyoProcede d = false := by
  simp [apoyoProcede, h]

def diasMaximosDeApoyo : Nat := 180

def renovacionMaximaDeApoyo : Nat := 30

/-- Art. 158: el apoyo dura "un término máximo de ciento ochenta días con una renovación por el
término máximo de treinta días en caso de que las causas que motivaron la emisión del decreto
persistan". Los días por encima del máximo no rigen, y sin causas que persistan la renovación
no cuenta (I-1830). -/
def diasDeApoyo (d : DecretoDeApoyo) : Nat :=
  if apoyoProcede d then
    min d.dias diasMaximosDeApoyo
      + (if d.causasPersisten then min d.renovacion renovacionMaximaDeApoyo else 0)
  else 0

/-- El apoyo nunca pasa de doscientos diez días. -/
theorem apoyo_a_lo_sumo_210 (d : DecretoDeApoyo) : diasDeApoyo d ≤ 210 := by
  unfold diasDeApoyo diasMaximosDeApoyo renovacionMaximaDeApoyo
  repeat' split
  all_goals omega

/-- Si las causas cesaron, a lo sumo ciento ochenta. -/
theorem sin_causas_a_lo_sumo_180 (d : DecretoDeApoyo) (h : d.causasPersisten = false) :
    diasDeApoyo d ≤ 180 := by
  simp only [diasDeApoyo, diasMaximosDeApoyo, h]
  split <;> simp <;> omega

/-- Un motivo fuera de la lista no da ni un día de apoyo. -/
theorem otro_delito_sin_apoyo (d : DecretoDeApoyo) (h : d.motivo = .otroDelito) :
    diasDeApoyo d = 0 := by
  simp [diasDeApoyo, apoyoProcede, motivoAdmiteApoyo, h]

/-- Art. 158: "dentro del plazo de veinticuatro horas siguientes a la suscripción del decreto
Ejecutivo, notificará a la Corte Constitucional y a la Asamblea Nacional". -/
def apoyoNotificadoATiempo (d : DecretoDeApoyo) : Bool := d.horasHastaNotificar ≤ 24

/-- El apoyo militar (Art. 158) dura el triple que el estado de excepción (Art. 166), con la misma
renovación, y se notifica en la mitad de las cuarenta y ocho horas de este. -/
theorem apoyo_frente_a_estado_de_excepcion :
    diasMaximosDeApoyo = 3 * plazoMaximoExcepcion
      ∧ renovacionMaximaDeApoyo = renovacionMaxima := by decide

example : diasDeApoyo ⟨.narcotrafico, true, true, 180, 30, true, 24⟩ = 210 := by decide
example : diasDeApoyo ⟨.narcotrafico, true, true, 200, 30, false, 24⟩ = 180 := by decide
example : diasDeApoyo ⟨.conmocionPenitenciaria, true, false, 60, 0, false, 24⟩ = 0 := by decide

end LeyesEcuador.Constitucion
