import LeyesEcuador.CodigoTributario.PlazosTributarios
import LeyesEcuador.COGEP.Terminos

/-!
# Medidas correctivas y compromisos de cese (LORCPM, Arts. 63, 73, 75, 76 y 89 a 93)

Autor: Daniel Sánchez

Las dos vías que no son una multa. La Superintendencia puede imponer medidas correctivas para
restablecer la competencia, además de la sanción. Y el operador puede ofrecer, antes de la
resolución, un compromiso de cese que cierra la investigación si se acepta.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

open COGEP (Calendario semanaHabil enTermino)
open CodigoTributario (Fecha sumarAnios)

/-! ## Arts. 73, 75 y 76: medidas correctivas -/

/-- Art. 73: "Además de la sanción que se imponga por infracción a la presente Ley, la
Superintendencia podrá dictar medidas correctivas". Pueden consistir, "entre otras", en estas. -/
inductive MedidaCorrectiva where
  /-- Art. 73, literal a): "El cese de la práctica anticompetitiva, inclusive bajo determinadas
  condiciones o plazos". -/
  | cese
  /-- b) Actividades o contratos para restablecer el proceso competitivo. -/
  | actividadesOContratos
  /-- Art. 73, literal c): "La inoponibilidad de las cláusulas o disposiciones anticompetitivas de
  actos jurídicos." -/
  | inoponibilidad
  | otra
  deriving DecidableEq, Repr

/-- Respuesta del operador a la notificación de medidas correctivas. -/
inductive RespuestaALaMedida where
  | acoge
  /-- Presentó descargo el día indicado; `fundado` dice si la Superintendencia lo halló fundado y
  suficiente. -/
  | descargo (dia : Nat) (fundado : Bool)
  | silencio
  deriving DecidableEq, Repr

/-- Art. 75: los operadores "tendrán un término de setenta y dos (72) horas para presentar el
descargo del que se creyeren asistidos, o acoger las medidas correctivas. Si el descargo fuere
infundado o insuficiente, la Superintendencia de Competencia Económica ordenará la aplicación de las
medidas correctivas". Por ser un término, las 72 horas son tres días hábiles (I-3017). El descargo
tardío vale como silencio. -/
def seAplicanLasMedidas (cal : Calendario) (notificacion : Nat) : RespuestaALaMedida → Bool
  | .descargo dia fundado => !(fundado && enTermino cal 3 notificacion dia)
  | _ => true

/-- Notificado un viernes (día 4), el descargo fundado del miércoles (día 9) evita la medida; el del
jueves, no. -/
example : seAplicanLasMedidas (semanaHabil []) 4 (.descargo 9 true) = false ∧
    seAplicanLasMedidas (semanaHabil []) 4 (.descargo 10 true) = true ∧
    seAplicanLasMedidas (semanaHabil []) 4 (.descargo 7 false) = true := by decide

/-- El descargo fundado del mismo día de la notificación también evita la medida. -/
example : seAplicanLasMedidas (semanaHabil []) 4 (.descargo 4 true) = false := by decide

/-- Cómo se cumplió una medida correctiva. -/
inductive Cumplimiento where
  | cabal
  | tardio
  | parcial
  | defectuoso
  | ninguno
  deriving DecidableEq, Repr

/-- Qué puede hacer la Superintendencia ante el incumplimiento, según los literales del Art. 76. -/
inductive ReaccionAlIncumplimiento where
  | medidasAdicionales
  | sanciones
  | interventorTemporal
  deriving DecidableEq, Repr

/-- Art. 76: si los operadores "no las han cumplido o lo han hecho de manera tardía, parcial o
defectuosa", caben medidas adicionales y sanciones. "En el caso del abuso de poder de mercado y
acuerdos colusorios, designar un interventor temporal del operador u operadores económicos
involucrados". -/
def reaccionPosible (c : Cumplimiento) (porAbusoOColusion : Bool) : ReaccionAlIncumplimiento → Bool
  | .interventorTemporal => c != .cabal && porAbusoOColusion
  | _ => c != .cabal

/-- En una concentración no cabe interventor, por grave que sea el incumplimiento. -/
theorem interventor_solo_por_abuso_o_colusion (c : Cumplimiento) :
    reaccionPosible c false .interventorTemporal = false := by
  simp [reaccionPosible]

/-! ## Arts. 63 y 89 a 91: compromisos de cese -/

/-- Una propuesta de compromiso. -/
structure Propuesta where
  /-- La resolución ya se dictó. -/
  yaHayResolucion : Bool
  /-- Reconoce todos o algunos hechos de la denuncia o de los cargos. -/
  reconoceHechos : Bool
  /-- El reconocimiento es verosímil a la luz de la prueba. -/
  reconocimientoVerosimil : Bool
  /-- Ofrece medidas que permiten verificar el cese. -/
  medidasVerificables : Bool
  /-- Garantiza que no serán reincidentes. -/
  garantizaNoReincidir : Bool
  deriving DecidableEq, Repr

/-- Art. 89: se presenta "Hasta antes de la resolución de la Superintendencia de Competencia
Económica". Art. 90: "en ejercicio de una facultad discrecional", se considera "el cumplimiento
concurrente de las siguientes condiciones": un reconocimiento que "debe resultar verosímil a la luz
de los medios de prueba", y "medidas correctivas que permitan verificar el cese de la práctica
anticompetitiva denunciada y que garanticen que no serán reincidentes." -/
def compromisoPuedeAprobarse (p : Propuesta) : Bool :=
  !p.yaHayResolucion && p.reconoceHechos && p.reconocimientoVerosimil && p.medidasVerificables &&
    p.garantizaNoReincidir

/-- Comprometerse a cesar sin reconocer ningún hecho no basta. -/
theorem sin_reconocimiento_no_hay_compromiso (p : Propuesta) (h : p.reconoceHechos = false) :
    compromisoPuedeAprobarse p = false := by
  simp [compromisoPuedeAprobarse, h]

/-- Art. 89: "La propuesta de compromiso será aprobada, modificada o rechazada hasta en el término
de cuarenta y cinco días, que decurren desde la fecha de presentación de la propuesta." -/
def compromisoDecididoATiempo (cal : Calendario) (presentacion decision : Nat) : Bool :=
  enTermino cal 45 presentacion decision

/-- Art. 89: se pueden suspender "los términos y plazos del trámite hasta por ciento veinte días
término para llegar a un compromiso". -/
def suspensionAdmisible (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 120)

/-- La suspensión máxima cubre los 45 días de la decisión y deja 75 hábiles más. -/
example : suspensionAdmisible 45 = true ∧ 120 - 45 = 75 := by decide

/-- Qué pasa con la investigación. -/
inductive EstadoDelTramite where
  | continua
  /-- Concluida, a la espera de que pasen los tres años del Art. 63. -/
  | concluida
  | archivada
  /-- Ejecución y sanciones por incumplir (Art. 92). -/
  | enEjecucion
  deriving DecidableEq, Repr

/-- Art. 91: "En caso de aceptarse el compromiso se tendrá por concluida la investigación o
denuncia. De no aceptarse el compromiso, se continuará con la investigación o denuncia." Art. 63:
"Transcurridos tres (3) años del cumplimiento del compromiso del presente Artículo, se ordenará el
archivo del procedimiento." Art. 92: por el incumplimiento se "iniciará el proceso de ejecución y
aplicación de las sanciones previstas en esta Ley".

La conclusión del Art. 91 no es el archivo: ese llega pasados los tres años (I-3018). Los tres años
terminan a la medianoche del día del aniversario (Código Civil, Art. 34), así que el archivo cabe desde
el día siguiente. -/
def estadoTrasElCompromiso (aceptado incumplido : Bool) (cumplimiento : Option Fecha) (hoy : Fecha) :
    EstadoDelTramite :=
  if !aceptado then .continua
  else if incumplido then .enEjecucion
  else match cumplimiento with
    | none => .concluida
    | some f => if hoy.noDespues (sumarAnios f 3) then .concluida else .archivada

/-- Cumplido el 10 de mayo de 2024, el trámite se archiva desde el 11 de mayo de 2027. -/
example :
    estadoTrasElCompromiso true false (some ⟨2024, 5, 10⟩) ⟨2027, 5, 10⟩ = .concluida ∧
      estadoTrasElCompromiso true false (some ⟨2024, 5, 10⟩) ⟨2027, 5, 11⟩ = .archivada ∧
      estadoTrasElCompromiso false false none ⟨2027, 5, 10⟩ = .continua := by decide

/-- Art. 93: el operador puede pedir la revisión del compromiso si "las condiciones en el mercado
relevante se modifiquen sustancialmente". -/
def puedePedirRevision (loAsumio cambioSustancialDelMercado : Bool) : Bool :=
  loAsumio && cambioSustancialDelMercado

end LeyesEcuador.PoderDeMercado
