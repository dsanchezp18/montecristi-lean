import LeyesEcuador.Basico

/-!
# Control ambiental, sustancias químicas y residuos (COAM, Arts. 196 a 242)

Autor: Daniel Sánchez

Art. 227:

> Se prohíbe la introducción o importación al país de residuos y desechos.

Auditorías y muestreo (Arts. 196 a 210), sustancias químicas (Arts. 213 a 223) y residuos
(Arts. 226 a 242). Lean prueba que los desechos peligrosos nunca se importan y que el silencio
ante una auditoría la aprueba.
-/

namespace LeyesEcuador.CodigoAmbiente

/-! ## Arts. 196 a 210: agua, auditorías y muestras -/

/-- Art. 196: las aguas residuales se reutilizan "siempre y cuando estas recuperen los niveles
cualitativos y cuantitativos que exija la autoridad competente y no se afecte la salubridad
pública". -/
def puedeReutilizarse (recuperaNiveles afectaSalubridad : Bool) : Bool :=
  recuperaNiveles && !afectaSalubridad

/-- Art. 206: la auditoría no la hace "el mismo consultor que elaboró los estudios ambientales o
la auditoría inmediata anterior", ni "Ningún servidor público que tenga relación de dependencia
con la Autoridad Ambiental Competente". -/
def puedeAuditar (hizoLosEstudios hizoLaAuditoriaAnterior dependeDeLaAutoridad : Bool) : Bool :=
  !hizoLosEstudios && !hizoLaAuditoriaAnterior && !dependeDeLaAutoridad

inductive Dictamen where
  | aprobada
  | observada
  | rechazada
  | pendiente
  deriving Repr, DecidableEq

/-- Art. 207: la norma secundaria fija el plazo, y "El incumplimiento de dicho plazo, por parte
de la Autoridad Ambiental Competente, conferirá a favor del operador la aprobación inmediata." El
informe lleva el día en que se emitió: el que llega vencido el plazo no quita la aprobación. -/
def dictamenDeAuditoria (plazo dias : Nat) (informe : Option (Dictamen × Nat)) : Dictamen :=
  match informe with
  | some (d, dia) => if dia ≤ plazo then d else .aprobada
  | none => if plazo < dias then .aprobada else .pendiente

theorem silencio_vencido_aprueba (plazo dias : Nat) (h : plazo < dias) :
    dictamenDeAuditoria plazo dias none = .aprobada := by
  simp [dictamenDeAuditoria, h]

/-- Un rechazo del día 40, con plazo de 30, llega tarde. -/
example : dictamenDeAuditoria 30 40 (some (.rechazada, 40)) = .aprobada ∧
    dictamenDeAuditoria 30 40 (some (.rechazada, 30)) = .rechazada := by decide

inductive Laboratorio where
  | acreditadoNacional
  | designado
  | acreditadoInternacional
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 209: laboratorios "acreditados ante el Servicio de Acreditación Ecuatoriano"; si no los
hay, designación, "y en última instancia, se podrá realizar con los que estén debidamente
acreditados a nivel internacional". -/
def laboratorio (hayAcreditado hayDesignado hayInternacional : Bool) : Laboratorio :=
  if hayAcreditado then .acreditadoNacional
  else if hayDesignado then .designado
  else if hayInternacional then .acreditadoInternacional
  else .ninguno

/-- Art. 210: la muestra se toma con un representante del operador o fedatario, los funcionarios y
el laboratorio. "Cuando se realicen de oficio o por denuncia la toma de muestras, no será
necesaria la presencia del representante del operador." -/
def tomaDeMuestraValida (deOficioODenuncia representanteDelOperador funcionarios
    representanteDelLaboratorio : Bool) : Bool :=
  (deOficioODenuncia || representanteDelOperador) && funcionarios && representanteDelLaboratorio

/-! ## Arts. 213 a 223: sustancias químicas -/

/-- Art. 213: "las autoridades aduaneras no tramitarán los certificados o permisos de importación
o exportación de estas sustancias, si los interesados no presentan la respectiva
autorización". Vale para las peligrosas o restringidas. -/
def aduanaTramita (peligrosaORestringida presentaAutorizacion : Bool) : Bool :=
  !peligrosaORestringida || presentaAutorizacion

inductive Actor where
  | importador
  | exportador
  | fabricante
  | acondicionador
  | contratadoParaLaGestion
  | tenedorPoseedorOPropietario
  | entregaOReceptorSinVerificar
  deriving Repr, DecidableEq

/-- Art. 216: el importador, exportador, fabricante y acondicionador responden solidariamente con
sus contratados; en las peligrosas "serán responsables solidarios el tenedor, poseedor o
propietario", y "También responderán solidariamente las personas que no realicen la verificación
de las autorizaciones administrativas y su vigencia". -/
def respondeSolidariamente (peligrosa : Bool) : Actor → Bool
  | .tenedorPoseedorOPropietario => peligrosa
  | .entregaOReceptorSinVerificar => peligrosa
  | _ => true

theorem peligrosas_amplian_la_solidaridad (a : Actor)
    (h : respondeSolidariamente false a = true) : respondeSolidariamente true a = true := by
  cases a <;> simp [respondeSolidariamente] at h ⊢

/-- Art. 219: las peligrosas "solo podrán almacenarse, transportarse y distribuirse con la
autorización administrativa correspondiente", y se prohíbe su contacto "con alimentos, medicina,
vestimenta y otros artículos que pongan en riesgo la salud o la integridad del ambiente". -/
def manejoDePeligrosaLicito (conAutorizacion enContactoConArticulosDeRiesgo : Bool) : Bool :=
  conAutorizacion && !enContactoConArticulosDeRiesgo

/-- Art. 221: el distribuidor no abastece "a quienes, teniendo la obligación de contar con la
autorización administrativa, no cuenten con dicha autorización". -/
def puedeAbastecer (compradorObligado compradorAutorizado : Bool) : Bool :=
  !compradorObligado || compradorAutorizado

/-- Art. 222: se prohíbe importar contaminantes orgánicos persistentes y sustancias agrícolas e
industriales prohibidas por instrumentos ratificados. Los estándares analíticos quedan a "las
condiciones para realizar análisis de laboratorio" que fije la norma secundaria. Que esos
estándares se puedan importar es una lectura (I-4629). -/
def importacionDeContaminanteAdmisible (persistenteOProhibida estandarAnaliticoAutorizado : Bool) :
    Bool :=
  !persistenteOProhibida || estandarAnaliticoAutorizado

/-- Art. 223: "Todo movimiento nacional o internacional de sustancias químicas, sin las
correspondientes autorizaciones, será considerado como ilícito". -/
def movimientoDeSustanciaIlicito (conAutorizaciones : Bool) : Bool := !conAutorizaciones

/-! ## Arts. 226 y 227: jerarquía e importación de residuos -/

inductive DestinoResiduo where
  | prevencion
  | minimizacion
  | aprovechamiento
  | eliminacion
  | disposicionFinal
  deriving Repr, DecidableEq

/-- Art. 226: "en orden de prioridad". El 1 es el preferido. -/
def prioridad : DestinoResiduo → Nat
  | .prevencion => 1
  | .minimizacion => 2
  | .aprovechamiento => 3
  | .eliminacion => 4
  | .disposicionFinal => 5

/-- Art. 226: "La disposición final se limitará a aquellos desechos que no se puedan aprovechar,
tratar, valorizar o eliminar en condiciones ambientalmente adecuadas y tecnológicamente
factibles." -/
def admiteDisposicionFinal (aprovechable tratable valorizable eliminable : Bool) : Bool :=
  !aprovechable && !tratable && !valorizable && !eliminable

theorem la_disposicion_final_es_lo_ultimo (d : DestinoResiduo) :
    prioridad d ≤ prioridad .disposicionFinal := by
  cases d <;> decide

inductive Residuo where
  | noPeligroso
  | especial
  | peligroso
  deriving Repr, DecidableEq

structure Importacion where
  clase : Residuo
  soloParaAprovechamiento : Bool
  hayCapacidadTecnica : Bool
  dentroDeLaDemandaNacional : Bool
  agotadaLaOfertaNacional : Bool
  /-- Art. 240: para los especiales. -/
  programaDeGestionIntegral : Bool
  justificacionTecnica : Bool
  deriving Repr, DecidableEq

/-- Art. 227: los no peligrosos y especiales entran "única y exclusivamente cuando se cumplan las
siguientes condiciones": "Cuando el fin solamente sea el aprovechamiento", capacidad técnica y
demanda nacional con la oferta del país agotada. Art. 240: los especiales exigen además "el
programa de gestión integral de estos residuos" y "la debida justificación técnica" (I-3906). -/
def puedeImportarse (i : Importacion) : Bool :=
  i.clase != .peligroso && i.soloParaAprovechamiento && i.hayCapacidadTecnica &&
    i.dentroDeLaDemandaNacional && i.agotadaLaOfertaNacional &&
    (i.clase != .especial || (i.programaDeGestionIntegral && i.justificacionTecnica))

theorem peligrosos_nunca_entran (i : Importacion) (h : i.clase = .peligroso) :
    puedeImportarse i = false := by
  simp [puedeImportarse, h]

example : puedeImportarse ⟨.noPeligroso, true, true, true, true, false, false⟩ = true ∧
    puedeImportarse ⟨.especial, true, true, true, true, false, true⟩ = false := by decide

/-! ## Arts. 237 a 242: desechos peligrosos y especiales -/

/-- Art. 237: "Todo generador y gestor de residuos y desechos peligrosos y especiales, deberán
obtener la autorización administrativa". La transferencia entre fases se permite "bajo el
otorgamiento de la autorización administrativa y su vigencia según corresponda". -/
def transferenciaPermitida (emisorAutorizado receptorAutorizado vigentes : Bool) : Bool :=
  emisorAutorizado && receptorAutorizado && vigentes

/-- Art. 238: el generador es titular y responsable del manejo "desde su generación hasta su
eliminación o disposición final"; responde solidariamente con sus contratados, y también quien no
verifica la autorización al entregar o recibir. -/
def respondeDelIncidente (esGenerador esContratadoDelGenerador noVerificoAutorizacion : Bool) :
    Bool :=
  esGenerador || esContratadoDelGenerador || noVerificoAutorizacion

structure Movimiento where
  autorizado : Bool
  cumpleLaAutorizacion : Bool
  consentimientoDeLosEstados : Bool
  declaracionesFalsasOFraude : Bool
  eliminacionDeliberadaContraLaLey : Bool
  deriving Repr, DecidableEq

/-- Art. 241: el movimiento transfronterizo es ilícito "Sin previa autorización emitida por la
Autoridad Ambiental Nacional o que se incumplan las obligaciones contenidas en ella", sin
consentimiento de los Estados, con falsedad o con eliminación deliberada. -/
def movimientoIlicito (m : Movimiento) : Bool :=
  !m.autorizado || !m.cumpleLaAutorizacion || !m.consentimientoDeLosEstados ||
    m.declaracionesFalsasOFraude || m.eliminacionDeliberadaContraLaLey

theorem licito_exige_todo (m : Movimiento) (h : movimientoIlicito m = false) :
    m.autorizado = true ∧ m.consentimientoDeLosEstados = true := by
  obtain ⟨a, c, e, f, g⟩ := m
  cases a <;> cases e <;> simp [movimientoIlicito] at h ⊢

/-- Art. 242: verificado el tráfico ilícito, "el cargamento de residuos o desechos no peligrosos,
peligrosos o especiales deberá ser devuelto al origen de procedencia a costo del exportador o
generador". La frase no nombra las sustancias químicas (I-3907). -/
def debeDevolverse (traficoIlicito esResiduoODesecho : Bool) : Bool :=
  traficoIlicito && esResiduoODesecho

end LeyesEcuador.CodigoAmbiente
