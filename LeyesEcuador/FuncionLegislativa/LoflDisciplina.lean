import LeyesEcuador.FuncionLegislativa.LoflAsambleistas
import LeyesEcuador.FuncionLegislativa.LoflLeyes
import LeyesEcuador.FuncionLegislativa.LoflJuicioPolitico

/-!
# Prohibiciones, Comité de Ética y sanciones (Ley Orgánica de la Función Legislativa, Arts. 161 a 173)

Autor: Daniel Sánchez

Hay dos caminos para sancionar a un asambleísta. La destitución, por las
prohibiciones del Art. 163, pasa por el Comité de Ética y pide dos tercios del
Pleno. Las faltas administrativas las sanciona el Consejo de Administración
Legislativa con suspensión sin remuneración, de uno a noventa días.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 161 y 167: servidores legislativos -/

/-- Art. 161: los tres grupos de servidores. -/
inductive ServidorLegislativo where
  /-- "luego de un proceso de oposición y méritos obtiene nombramiento". -/
  | permanente
  /-- "presta servicios mediante contrato en calidad de asesores, asistentes de los asambleístas".
  -/
  | ocasional
  | libreNombramiento
  deriving Repr, DecidableEq

/-- Art. 161: "La renovación de los contratos no otorga estabilidad ni permanencia". Solo el
personal permanente tiene nombramiento por concurso. -/
def tieneEstabilidad (s : ServidorLegislativo) (_renovaciones : Nat) : Bool := s == .permanente

theorem renovar_no_da_estabilidad (r : Nat) : tieneEstabilidad .ocasional r = false := rfl

/-- Art. 167: la suspensión o la destitución de un servidor "será impuesta por la Presidenta o
Presidente de la Asamblea Nacional o de la autoridad que este delegare, previo sumario
administrativo". -/
def sancionaServidor (competente sumarioPrevio : Bool) : Bool := competente && sumarioPrevio

/-! ## Art. 163: prohibiciones -/

/-- Las siete prohibiciones, con sus excepciones. -/
structure Conducta where
  otraFuncionIncompatible : Bool
  esDocenciaUniversitariaCompatible : Bool
  recursosDelPresupuesto : Bool
  sonParaLaAsamblea : Bool
  gestionaNombramientos : Bool
  /-- Dietas u otros ingresos públicos ajenos a su función. -/
  dietasAjenas : Bool
  /-- Lo que cobra a su propio equipo de trabajo. -/
  cobraASuEquipo : Bool
  nombramientoRemunerado : Bool
  directorioEstatal : Bool
  contratoSectorPublico : Bool
  deriving Repr

/-- Art. 163, numeral 1: no puede desempeñar otra función incompatible "excepto la docencia
universitaria siempre que su horario lo permita". Numeral 2: no puede manejar recursos del
Presupuesto "salvo los destinados al funcionamiento administrativo de la Asamblea Nacional". Numeral
4: las dietas ajenas incluyen "la recepción de supuestos derechos, comisiones, cuotas, aportes,
contribuciones, rentas, intereses, remuneraciones o gratificaciones no debidas por parte del equipo
de trabajo a su cargo". -/
def incurreEnProhibicion (c : Conducta) : Bool :=
  (c.otraFuncionIncompatible && !c.esDocenciaUniversitariaCompatible)
    || (c.recursosDelPresupuesto && !c.sonParaLaAsamblea) || c.gestionaNombramientos
    || c.dietasAjenas || c.cobraASuEquipo || c.nombramientoRemunerado || c.directorioEstatal
    || c.contratoSectorPublico

/-- Son las prohibiciones del Art. 127 de la Constitución; la ley aclara que cobrar a su propio
equipo cuenta como percibir ingresos ajenos. -/
theorem prohibiciones_como_art127 (c : Conducta) :
    incurreEnProhibicion c = perdioCalidadAsambleista
      (c.otraFuncionIncompatible && !c.esDocenciaUniversitariaCompatible)
      (c.recursosDelPresupuesto && !c.sonParaLaAsamblea) c.gestionaNombramientos
      (c.dietasAjenas || c.cobraASuEquipo) c.nombramientoRemunerado c.directorioEstatal
      c.contratoSectorPublico := by
  simp [incurreEnProhibicion, perdioCalidadAsambleista, Bool.or_assoc]

/-- Art. 163: pierde la calidad de asambleísta "luego del trámite previsto en los artículos
siguientes y con el voto favorable de la mayoría calificada de la Asamblea Nacional". -/
def destituyeAsambleista (c : Conducta) (tramiteCumplido : Bool) (votos miembros : Nat) : Bool :=
  incurreEnProhibicion c && tramiteCumplido && calificada votos miembros

/-- La Constitución dice que quien incumpla "perderá la calidad de asambleísta" y no habla de votos.
Con esta ley, cobrar a su equipo no cuesta el escaño si solo 100 de 151 votan a favor de la
destitución. -/
theorem la_ley_pone_un_voto :
    let c : Conducta := ⟨false, false, false, false, false, false, true, false, false, false⟩
    incurreEnProhibicion c = true ∧ destituyeAsambleista c true 100 151 = false ∧
      destituyeAsambleista c true 101 151 = true := by decide

/-- Art. 163: "La o el asambleísta destituido quedará inhabilitado para ejercer cargo público por
dos años." Los dos años son 730 días, como en la censura del Art. 85. -/
def inhabilitadoPorDestitucion (diasDesdeLaDestitucion : Nat) : Bool :=
  decide (diasDesdeLaDestitucion ≤ 730)

/-- Perder el escaño inhabilita el mismo tiempo que una censura en juicio político. -/
theorem inhabilitacion_como_la_censura (d : Nat) :
    inhabilitadoPorDestitucion d = inhabilitadaPorCensura d := rfl

/-- Dar clases en la universidad en un horario compatible no es causal. -/
example : incurreEnProhibicion ⟨true, true, false, false, false, false, false, false, false, false⟩ = false := by
  decide

/-! ## Art. 164: Comité de Ética -/

/-- Quién aspira a integrar el Comité. -/
structure CandidatoEtica where
  integraElCal : Bool
  presideOVicepresideComisionPermanente : Bool
  integraFiscalizacion : Bool
  deriving Repr

/-- Art. 164: "Las y los miembros del Consejo de Administración Legislativa, las y los presidentes y
las y los vicepresidentes de las comisiones especializadas permanentes; y, los miembros de la
Comisión de Fiscalización y Control Político no podrán ser miembros del Comité de Ética." -/
def puedeIntegrarComiteDeEtica (c : CandidatoEtica) : Bool :=
  !c.integraElCal && !c.presideOVicepresideComisionPermanente && !c.integraFiscalizacion

/-- Art. 164: son "cinco miembros permanentes designados, de manera individual, por el Pleno de la
Asamblea Nacional con el voto favorable de la mayoría absoluta de sus integrantes", "de entre
asambleístas pertenecientes a diferentes bancadas", y "Al menos uno de sus integrantes pertenecerá a
la bancada con menor número de asambleístas". Cada integrante se da con su bancada y sus votos. La
paridad de género en un comité de cinco es no más de tres de un género (I-2629). Si no hay cinco
bancadas, se puede nominar "a cualquier integrante de la Asamblea Nacional". -/
def comiteDeEticaValido (integrantes : List (Nat × Nat)) (bancadas bancadaMenor mujeres miembros : Nat) : Bool :=
  integrantes.length == 5
    && integrantes.all (fun i => absolutaLofl i.2 miembros)
    && integrantes.any (fun i => i.1 == bancadaMenor)
    && (decide (bancadas < 5) || (integrantes.map (·.1)).eraseDups.length == 5)
    && decide (2 ≤ mujeres) && decide (mujeres ≤ 3)

example : comiteDeEticaValido [(1, 77), (2, 80), (3, 90), (4, 77), (5, 77)] 5 5 3 151 = true ∧
    comiteDeEticaValido [(1, 77), (1, 80), (3, 90), (4, 77), (5, 77)] 5 5 3 151 = false ∧
    comiteDeEticaValido [(1, 77), (1, 80), (2, 90), (2, 77), (3, 77)] 3 3 2 151 = true ∧
    comiteDeEticaValido [(1, 77), (2, 80), (3, 90), (4, 77), (5, 76)] 5 5 3 151 = false := by decide

/-! ## Art. 166: denuncia e investigación -/

/-- Quién denuncia. -/
inductive Denunciante where
  | asambleistas (respaldo miembros : Nat)
  /-- Un funcionario de la Asamblea. -/
  | funcionario
  | otraPersona
  deriving Repr, DecidableEq

/-- Art. 166: la denuncia es "respaldada al menos por el 10% de los miembros de la Asamblea
Nacional" y lleva "el reconocimiento de firma ante notario público". Los funcionarios de la Asamblea
la presentan "directamente" ante el Consejo solo por el cobro a su equipo de trabajo. -/
def denunciaAdmisible (d : Denunciante) (firmaAnteNotario motivadaConPruebas porCobroASuEquipo : Bool) : Bool :=
  firmaAnteNotario && motivadaConPruebas &&
    match d with
    | .asambleistas r n => decide (1 ≤ r) && alMenos 1 10 r n
    | .funcionario => porCobroASuEquipo
    | .otraPersona => false

/-- Dieciséis asambleístas denuncian cualquier prohibición. Una sola persona del equipo denuncia que
le cobraron, y no puede denunciar otra cosa. -/
theorem quien_puede_denunciar :
    denunciaAdmisible (.asambleistas 16 151) true true false = true ∧
      denunciaAdmisible (.asambleistas 15 151) true true false = false ∧
      denunciaAdmisible .funcionario true true true = true ∧
      denunciaAdmisible .funcionario true true false = false := by decide

/-- Art. 165: el Comité inicia la investigación "previa denuncia y de conformidad con esta Ley",
solo por las infracciones del Art. 163 de esta ley, que son las del Art. 127 de la Constitución.
Art. 164: "no podrá actuar de oficio". -/
def comiteInvestiga (hayDenunciaCalificada : Bool) (c : Conducta) : Bool :=
  hayDenunciaCalificada && incurreEnProhibicion c

/-- Un hecho evidente sin denuncia no se investiga. -/
theorem sin_denuncia_no_hay_investigacion (c : Conducta) : comiteInvestiga false c = false := rfl

/-- Los plazos máximos del Art. 166, en días: remisión al Consejo "en un plazo máximo de tres días"
(3), calificación "en el plazo máximo de cinco días" (5), completar la denuncia "en el plazo máximo
de tres días" (3, si hizo falta), remisión al Comité "dentro del plazo de cinco días" (5),
notificación "dentro del plazo de tres días" (3), pruebas "dentro de los siguientes diez días" (10),
proyecto de informe "en el plazo de cinco días" (5), aprobación "en el plazo máximo de setenta y dos
horas" (3), actas "en el plazo de dos días" (2, si no se aprobó) y orden del día "En un plazo máximo
de cinco días" (5). -/
def plazosDeEtica (seCompleto sinInformeAprobado : Bool) : List Nat :=
  [3, 5] ++ (if seCompleto then [3] else []) ++ [5, 3, 10, 5, 3]
    ++ (if sinInformeAprobado then [2] else []) ++ [5]

/-- Art. 166: el Comité aprueba el proyecto de informe "con el voto favorable de la mayoría absoluta
de sus miembros". Se aplica el Art. 8, como en las comisiones (I-2602). -/
def apruebaInformeDeEtica (votos : Nat) : Bool := absolutaLofl votos 5

/-- Tres de cinco es más de la mitad, y con la definición de esta ley no alcanza: hacen falta
cuatro. -/
theorem etica_pide_cuatro_de_cinco :
    mayoriaAbsoluta 3 5 = true ∧ apruebaInformeDeEtica 3 = false ∧ apruebaInformeDeEtica 4 = true := by
  decide

/-- La denuncia llega al Pleno en 39 días, o en 44 si hubo que completarla y el Comité no aprobó el
informe. -/
theorem etica_entre_39_y_44_dias :
    (plazosDeEtica false false).sum = 39 ∧ (plazosDeEtica true true).sum = 44 := by decide

/-- Art. 166: "Calificada la denuncia, el proceso no podrá verse interrumpido por renuncia posterior
de la o el asambleísta investigado." -/
def procesoContinua (denunciaCalificada renuncio : Bool) : Bool := denunciaCalificada || !renuncio

/-- Renunciar antes de la calificación sí detiene el proceso, según el texto. -/
theorem renuncia_antes_de_calificar :
    procesoContinua false true = false ∧ procesoContinua true true = true := by decide

/-- Art. 166: la defensa habla "por un tiempo máximo de una hora", cada denunciante "por el tiempo
máximo de treinta minutos cada uno" y la réplica dura "un tiempo máximo de treinta minutos". Minutos
de la defensa y de la acusación. -/
def minutosEnElPleno (denunciantes : Nat) : Nat × Nat := (60 + 30, 30 * denunciantes)

/-- Con más de tres denunciantes la acusación tiene más tiempo que la defensa. Con los dieciséis que
hacen falta, ocho horas contra una y media, si los dieciséis intervienen. -/
theorem acusacion_con_mas_tiempo :
    (minutosEnElPleno 3).1 = (minutosEnElPleno 3).2 ∧ minutosEnElPleno 16 = (90, 8 * 60) := by decide

/-! ## Arts. 168 a 171: faltas administrativas -/

/-- Art. 168: "Las faltas en las que pueden incurrir las y los asambleístas son las siguientes":
leves, graves y muy graves. -/
inductive Falta where
  | leve
  | grave
  | muyGrave
  deriving Repr, DecidableEq

/-- Días de suspensión sin remuneración. Art. 169: "de uno a ocho días". Art. 170: "de nueve a
treinta días". Art. 171: "de treinta y un a noventa días". -/
def sancionValida (f : Falta) (dias : Nat) : Bool :=
  match f with
  | .leve => decide (1 ≤ dias) && decide (dias ≤ 8)
  | .grave => decide (9 ≤ dias) && decide (dias ≤ 30)
  | .muyGrave => decide (31 ≤ dias) && decide (dias ≤ 90)

/-- Los tres rangos cubren de 1 a 90 días sin huecos ni solapes: cada suspensión corresponde a un
solo nivel. -/
theorem rangos_sin_huecos (d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ 90) :
    ∃ f, sancionValida f d = true ∧ ∀ g, sancionValida g d = true → g = f := by
  by_cases a : d ≤ 8
  · refine ⟨.leve, by simp [sancionValida]; omega, ?_⟩
    intro g hg
    cases g <;> simp [sancionValida] at hg ⊢ <;> omega
  · by_cases b : d ≤ 30
    · refine ⟨.grave, by simp [sancionValida]; omega, ?_⟩
      intro g hg
      cases g <;> simp [sancionValida] at hg ⊢ <;> omega
    · refine ⟨.muyGrave, by simp [sancionValida]; omega, ?_⟩
      intro g hg
      cases g <;> simp [sancionValida] at hg ⊢ <;> omega

/-- Reincidir sube de nivel. Art. 170, numeral 6: "Reincidir en el cometimiento de las faltas leves"
es grave. Art. 171, numeral 8: "Reincidir en el cometimiento de faltas graves" es muy grave. Una
falta muy grave repetida no tiene un nivel más alto. -/
def porReincidencia : Falta → Falta
  | .leve => .grave
  | .grave => .muyGrave
  | .muyGrave => .muyGrave

/-- Lo que cuesta faltar sin justificación. -/
inductive ConsecuenciaDeFaltar where
  | falta (f : Falta)
  | abandonoDelCargo
  deriving Repr, DecidableEq

/-- Art. 169, numeral 2: "Faltar injustificadamente, retrasarse o ausentarse de las sesiones" es
leve. Art. 170, numeral 2: "Faltar injustificadamente a cinco sesiones o más consecutivas en el
Pleno o en las comisiones, en el período de un mes" es grave. Art. 171, numeral 7: faltar "por más
de quince días consecutivos" es muy grave. Art. 114: más de treinta días consecutivos es abandono.
Rige la consecuencia más alta que se cumpla (I-2628). -/
def porFaltar (sesionesSeguidasEnElMes diasSeguidos : Nat) : ConsecuenciaDeFaltar :=
  if abandonaElCargo diasSeguidos 0 then .abandonoDelCargo
  else if 15 < diasSeguidos then .falta .muyGrave
  else if 5 ≤ sesionesSeguidasEnElMes then .falta .grave
  else .falta .leve

/-- La escalera de las ausencias, en sus bordes. -/
theorem escalera_de_ausencias :
    porFaltar 4 15 = .falta .leve ∧ porFaltar 5 15 = .falta .grave ∧ porFaltar 5 16 = .falta .muyGrave ∧
      porFaltar 5 30 = .falta .muyGrave ∧ porFaltar 5 31 = .abandonoDelCargo := by decide

/-- La suspensión más larga, noventa días, no quita el escaño: la suspensión no está entre las
causas de cesación del Art. 115. Faltar treinta y un días sí lo quita. -/
theorem suspension_no_es_destitucion :
    sancionValida .muyGrave 90 = true ∧ sancionValida .muyGrave 91 = false ∧
      porFaltar 0 31 = .abandonoDelCargo := by decide

/-- La agresión entre asambleístas: Art. 170, numeral 1, "Agredir de palabra" es grave; Art. 171,
numeral 2, "Agredir físicamente" es muy grave; y Art. 171, numeral 5, "Expresarse con términos
ofensivos, discriminatorios o que inciten al odio" en una sesión es muy grave. -/
def porAgresion (fisica enSesionConTerminosOfensivos : Bool) : Falta :=
  if fisica || enSesionConTerminosOfensivos then .muyGrave else .grave

/-- El mismo insulto pesa más dentro de la sesión: hasta treinta días fuera y desde treinta y uno en
el Pleno. -/
theorem insulto_en_sesion_pesa_mas :
    porAgresion false false = .grave ∧ porAgresion false true = .muyGrave := by decide

/-- Art. 170, numeral 4: es falta grave "exceder los plazos y términos previstos en esta Ley y los
reglamentos institucionales para la presentación de informes para primer y segundo debate". Aquí, el
plazo del informe para primer debate (Art. 58). Una prórroga fuera del rango de veinte a noventa días
no alarga el plazo. -/
def faltaPorInformeTardio (dias : Nat) (prorroga : Option Nat) (consultaPrelegislativa : Bool) :
    Option Falta :=
  let extra := match prorroga with
    | some p => if 20 ≤ p ∧ p ≤ 90 then p else 0
    | none => 0
  if !consultaPrelegislativa && decide (90 + extra < dias) then some .grave else none

/-- Una prórroga de diez días no existe en la ley y no salva al informe del día 95; una de veinte sí. -/
example : faltaPorInformeTardio 95 (some 10) false = some .grave ∧
    faltaPorInformeTardio 95 (some 20) false = none := by decide

/-- El informe del día 91 sin prórroga le cuesta a la comisión una falta grave, con al menos nueve
días sin remuneración. Todo informe a tiempo está libre de ella. -/
theorem informe_tardio_es_falta_grave :
    faltaPorInformeTardio 91 none false = some .grave ∧ faltaPorInformeTardio 90 none false = none ∧
      sancionValida .grave 8 = false := by decide

theorem informe_a_tiempo_sin_falta (d : Nat) (p : Option Nat) (c : Bool)
    (h : informePrimerDebateATiempo d p c = true) : faltaPorInformeTardio d p c = none := by
  cases c <;> cases p <;> simp [informePrimerDebateATiempo, faltaPorInformeTardio] at h ⊢
  · omega
  · split <;> omega

/-! ## Art. 173: trámite de la queja -/

/-- Art. 173: la queja pasa al Consejo "en el plazo de tres días", que la califica "en el plazo de
tres días"; puede pedir "que sea completada en tres días más"; y se contesta "en el plazo de tres
días". El artículo no fija plazo para resolver. -/
def plazosDeLaQueja (seCompleto : Bool) : List Nat := [3, 3] ++ (if seCompleto then [3] else []) ++ [3]

/-- De nueve a doce días hasta la contestación, sin plazo para la resolución. -/
example : (plazosDeLaQueja false).sum = 9 ∧ (plazosDeLaQueja true).sum = 12 := by decide

end LeyesEcuador.FuncionLegislativa
