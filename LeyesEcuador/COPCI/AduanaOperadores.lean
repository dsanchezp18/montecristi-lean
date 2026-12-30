import LeyesEcuador.Basico

/-!
# Sanciones a operadores, agentes de aduana y operadores autorizados (COPCI, Arts. 198, 199, 227, 229 a innumerado-tras-231-1)

Autor: Daniel Sánchez

Cuándo se suspende o cancela a un depósito, almacén libre o courier; la licencia del agente de
aduana y sus auxiliares; el Operador Económico Autorizado; y el Comité Nacional de Facilitación
del Comercio y Logística.
-/

namespace LeyesEcuador.COPCI

/-! ## Arts. 198 y 199: suspensión y cancelación de operadores -/

/-- Art. 198: serán sancionados "con suspensión de hasta 60 días". -/
def suspensionValida (dias : Nat) : Bool := decide (dias ≤ 60)

/-- Art. 198, numeral 4, letras a) y b): el courier se suspende cuando "Incurran en
fraccionamiento por 3 ocasiones" o cuando la falta reglamentaria alcance "más del 10% de la
cantidad de declaraciones presentadas en un mismo mes". La ley no dice en qué periodo se cuentan
las tres ocasiones (I-3709). Letras c), d) y e): también si no conserva los registros, no responde
por los daños o no actualiza el inventario. -/
def courierSuspendible (fraccionamientos declaracionesConFalta declaracionesDelMes : Nat)
    (incumpleRegistrosDanosOInventario : Bool) : Bool :=
  incumpleRegistrosDanosOInventario || decide (3 ≤ fraccionamientos) ||
    decide (declaracionesDelMes * 10 < declaracionesConFalta * 100)

/-- Diez de cien no basta; once, sí. -/
example : courierSuspendible 0 10 100 false = false ∧ courierSuspendible 0 11 100 false = true ∧
    courierSuspendible 3 0 100 false = true ∧ courierSuspendible 0 0 100 true = true := by decide

structure HistorialDelOperador where
  mantieneRequisitos : Bool
  usaLosRecintosParaLoAutorizado : Bool
  /-- Solo para depósitos temporales: delito declarado en sentencia ejecutoriada. -/
  depositoUsadoParaDelito : Bool
  mesesSinActividad : Nat
  causalesDeSuspensionEnElEjercicio : Nat
  incumplioSuspension : Bool
  deriving Repr, DecidableEq

/-- Art. 199: cancelan la autorización no mantener los requisitos; destinar los recintos a otros
fines; usar el depósito temporal para un delito "declarado en sentencia ejecutoriada"; no ejercer
"por el plazo de seis meses consecutivos"; incurrir en causal de suspensión "por más de dos (2)
veces dentro del mismo ejercicio fiscal"; e incumplir la suspensión. -/
def procedeCancelacion (h : HistorialDelOperador) : Bool :=
  !h.mantieneRequisitos || !h.usaLosRecintosParaLoAutorizado || h.depositoUsadoParaDelito ||
    decide (6 ≤ h.mesesSinActividad) || decide (2 < h.causalesDeSuspensionEnElEjercicio) ||
    h.incumplioSuspension

/-- Con dos causales en el año no se cancela; con la tercera, sí. -/
example : procedeCancelacion ⟨true, true, false, 0, 2, false⟩ = false ∧
    procedeCancelacion ⟨true, true, false, 0, 3, false⟩ = true := by decide

/-! ## Art. 227: el agente de aduana -/

/-- Art. 227: "Dicha licencia tendrá un plazo de duración de 5 años, la cual puede ser renovada
por el mismo plazo." Meses completos. -/
def licenciaVigente (mesesDesdeOtorgamientoORenovacion : Nat) : Bool :=
  decide (mesesDesdeOtorgamientoORenovacion < 60)

/-- Art. 227: en los despachos en que interviene, el agente "es responsable solidario de la
obligación tributaria aduanera", pero "el agente de aduanas no será responsable por la
valoración de las mercancías". Lo que se le puede cobrar. -/
def cobrableAlAgente (intervino : Bool) (obligacion porDiferenciaDeValoracion : Centavos) :
    Centavos :=
  if intervino then obligacion - porDiferenciaDeValoracion else 0

theorem agente_no_responde_por_valoracion (o : Centavos) : cobrableAlAgente true o o = 0 := by
  simp [cobrableAlAgente]

/-! ## Art. 229: sanciones al agente -/

structure HistorialDelAgente where
  faltasReglamentariasEn12Meses : Nat
  /-- Contravenciones de las letras g) e i) del Art. 190, sumadas (I-3710). -/
  contravencionesEn12Meses : Nat
  incumpleObligaciones : Bool
  elHechoEsDelitoOContravencion : Bool
  deriving Repr, DecidableEq

/-- Art. 229, numeral 1: "suspensión de su licencia hasta por sesenta (60) días calendario" por
tres faltas reglamentarias "dentro de un período de 12 meses", tres contravenciones en ese
período o incumplir sus obligaciones, "Siempre que el hecho no constituya delito o contravención",
lo que se lee solo para la última causal (I-4619). -/
def procedeSuspensionDeAgente (h : HistorialDelAgente) : Bool :=
  decide (3 ≤ h.faltasReglamentariasEn12Meses) || decide (3 ≤ h.contravencionesEn12Meses) ||
    (h.incumpleObligaciones && !h.elHechoEsDelitoOContravencion)

structure CausalesDeCancelacion where
  suspensionesEn12Meses : Nat
  sentenciadoPorDelitoAduanero : Bool
  noConservaElArchivo : Bool
  fallecidoODisuelto : Bool
  deriving Repr, DecidableEq

/-- Art. 229, numeral 2: cancelan la licencia la "reincidencia en la suspensión de la licencia
dentro de un período de 12 meses", la sentencia por delitos aduaneros, no conservar el archivo y
el fallecimiento o disolución. -/
def procedeCancelacionDeAgente (c : CausalesDeCancelacion) : Bool :=
  decide (2 ≤ c.suspensionesEn12Meses) || c.sentenciadoPorDelitoAduanero ||
    c.noConservaElArchivo || c.fallecidoODisuelto

theorem primera_suspension_no_cancela :
    procedeCancelacionDeAgente ⟨1, false, false, false⟩ = false := by decide

/-! ## Art. 230: auxiliares del agente -/

inductive Acto where
  | firmarDeclaracion
  | otroAnteLaAduana
  deriving Repr, DecidableEq

/-- Art. 230: los auxiliares actúan en representación del agente, "excepto en la firma de la
declaración". "La credencial del auxiliar tendrá vigencia mientras esté vigente la credencial
del agente de aduana y preste sus servicios a éste." Se cancela, entre otras causas, por
sentencia por delitos contra la administración aduanera. -/
def auxiliarPuede (agenteVigente prestaServicios credencialCancelada : Bool) (a : Acto) : Bool :=
  agenteVigente && prestaServicios && !credencialCancelada && a == .otroAnteLaAduana

theorem auxiliar_no_firma (v s c : Bool) : auxiliarPuede v s c .firmarDeclaracion = false := by
  simp [auxiliarPuede]

/-! ## Art. 231: Operador Económico Autorizado -/

structure Solicitante where
  cumpleNormasDeSeguridad : Bool
  sentenciadoPorDelitoAduanero : Bool
  /-- Algún representante, socio o accionista sentenciado (personas jurídicas). -/
  representanteOSocioSentenciado : Bool
  excluidoPorSimulacion : Bool
  deriving Repr, DecidableEq

/-- Art. 231: "No serán Operadores Económicos Autorizados quienes hayan sido sentenciados por
delitos contra la administración aduanera, ni las personas jurídicas cuyos representantes, socios
o accionistas estén incursos en dicha situación." Quien simule, y quien lo ayude, pierde la
calidad y no vuelve a ser autorizado. -/
def puedeSerOEA (s : Solicitante) : Bool :=
  s.cumpleNormasDeSeguridad && !s.sentenciadoPorDelitoAduanero &&
    !s.representanteOSocioSentenciado && !s.excluidoPorSimulacion

theorem socio_sentenciado_excluye (s : Solicitante) (h : s.representanteOSocioSentenciado = true) :
    puedeSerOEA s = false := by
  simp [puedeSerOEA, h]

/-! ## Art. innumerado tras el 231: el Comité de Facilitación del Comercio -/

inductive Miembro where
  | rectorDeProduccionYComercioExterior
  | autoridadAduanera
  | rectorAgricola
  | regulacionFitoYZoosanitaria
  | vigilanciaSanitaria
  | rectorDeSeguridadPublica
  | rectorDeTransporte
  | otraPorDecreto
  | invitado
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-231-1: el Comité tiene siete instituciones y "Las demás instituciones que
determine el Presidente de la República mediante decreto ejecutivo". Los convocados "tendrán
derecho a voz, pero no a voto". -/
def vota : Miembro → Bool
  | .invitado => false
  | _ => true

def miembrosFijos : List Miembro :=
  [.rectorDeProduccionYComercioExterior, .autoridadAduanera, .rectorAgricola,
    .regulacionFitoYZoosanitaria, .vigilanciaSanitaria, .rectorDeSeguridadPublica,
    .rectorDeTransporte]

theorem siete_miembros_fijos : miembrosFijos.length = 7 ∧ miembrosFijos.all vota = true := by
  decide

/-- Art. innumerado-tras-231-1: preside "el ministerio rector de la política comercio exterior e
inversiones", que es además Secretaría Técnica; "La autoridad aduanera nacional ejercerá la
Vicepresidencia del Comité." -/
def presidencia : Miembro := .rectorDeProduccionYComercioExterior

def vicepresidencia : Miembro := .autoridadAduanera

end LeyesEcuador.COPCI
