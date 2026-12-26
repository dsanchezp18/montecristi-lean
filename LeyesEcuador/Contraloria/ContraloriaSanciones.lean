import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion

/-!
# Multas y destitución (Ley Orgánica de la Contraloría General del Estado, Arts. 46, 47, 48, 49 y 51)

Autor: Daniel Sánchez

La multa administrativa va de una a veinte remuneraciones básicas unificadas del
trabajador del sector privado, que son el salario básico unificado de cada año.
La destitución se suma a la multa y la ejecuta la autoridad nominadora.

La Corte Nacional fijó que los sesenta días para resolver son un plazo perentorio
que vale también para la multa (Resolución 13-2024, R.O.-2S. 631, 28-VIII-2024).

Sobre la destitución de autoridades de elección popular, la Corte Constitucional
aceptó un caso contra una sentencia que no revisó si había base legal clara para
esa sanción (2818-22-EP/26). No anuló el Art. 46 y dijo que no se pronunciaba sobre
la vulneración directa de los derechos de participación (I-2810).
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.COGEP

/-! ## Art. 46: multa y destitución -/

/-- Art. 46: "multa de una a veinte remuneraciones básicas unificadas del trabajador del
sector privado". El año es el de la falta (I-2809). Un año sin salario básico registrado
no permite validar la multa. -/
def multaAdministrativaValida (anioDeLaFalta : Nat) (multa : Centavos) : Bool :=
  match Acuerdos.salarioBasico anioDeLaFalta with
  | none => false
  | some sbu => decide (1 * sbu ≤ multa ∧ multa ≤ 20 * sbu)

/-- En 2026 la multa va de US$ 482 a US$ 9.640. -/
theorem multa_de_2026 :
    multaAdministrativaValida 2026 (usd 482) = true ∧
      multaAdministrativaValida 2026 (usd 9640) = true ∧
      multaAdministrativaValida 2026 (usd 481) = false ∧
      multaAdministrativaValida 2026 (usd 9641) = false := by decide

/-- El año importa: la multa mínima de 2024 ya no alcanza para una falta de 2026, y la
máxima de 2026 pasa el tope de una falta de 2024. -/
theorem el_anio_cambia_el_rango :
    multaAdministrativaValida 2024 (usd 460) = true ∧
      multaAdministrativaValida 2026 (usd 460) = false ∧
      multaAdministrativaValida 2024 (usd 9640) = false := by decide

/-- Los criterios para graduar la sanción. -/
inductive CriterioDeGraduacion where
  | accionUOmision
  | jerarquia
  | gravedad
  | ineficiencia
  | volumenDeRecursos
  | reincidencia
  deriving Repr, DecidableEq

/-- Art. 46: las sanciones se gradúan "entre el mínimo y el máximo", "debiendo
considerarse los siguientes criterios": "la acción u omisión del servidor; la jerarquía
del sujeto pasivo de la sanción; la gravedad de la falta; la ineficiencia en la gestión
según la importancia del interés protegido; el volumen e importancia de los recursos
comprometidos; el haber incurrido en el hecho por primera vez o en forma reiterada". La
multa está graduada si la resolución considera los seis. -/
def multaGraduada (considerados : List CriterioDeGraduacion) : Bool :=
  [CriterioDeGraduacion.accionUOmision, .jerarquia, .gravedad, .ineficiencia,
    .volumenDeRecursos, .reincidencia].all considerados.contains

example : multaGraduada [.gravedad, .reincidencia] = false := by decide

/-- Quién comete la falta. -/
inductive Sancionado where
  | servidorDesignado
  | autoridadDeEleccionPopular
  /-- De una entidad de derecho privado con participación estatal. -/
  | personalDeEntidadPrivada
  deriving Repr, DecidableEq

/-- Art. 46: además de la multa, el servidor puede "ser destituido del cargo, de
conformidad con la Ley", "de acuerdo a la gravedad de la falta cometida". `otraLeyClara`
es si una ley previa y clara prevé destituir a esa autoridad. Para las autoridades de
elección popular el modelo la exige (I-2810). La gravedad la juzga la Contraloría. -/
def cabeDestitucion (s : Sancionado) (hayCausal laGravedadLoAmerita otraLeyClara : Bool) :
    Bool :=
  hayCausal && laGravedadLoAmerita &&
    match s with
    | .servidorDesignado | .personalDeEntidadPrivada => true
    | .autoridadDeEleccionPopular => otraLeyClara

/-- Con la misma falta y sin otra ley, se destituye al servidor designado y no a la
autoridad elegida. -/
theorem eleccion_popular_pide_ley_clara :
    cabeDestitucion .servidorDesignado true true false = true ∧
      cabeDestitucion .autoridadDeEleccionPopular true true false = false := by decide

/-! ## Art. 47: multa a quien no colabora con el examen -/

/-- Art. 47: las personas privadas que no comparecen, no exhiben documentos o no dan
confirmaciones escritas a los auditores "serán sancionados por la Contraloría General del
Estado con multa de diez a quinientos dólares". -/
def multaPorContravencionValida (multa : Centavos) : Bool :=
  decide (usd 10 ≤ multa ∧ multa ≤ usd 500)

example : multaPorContravencionValida (usd 10) = true ∧
    multaPorContravencionValida (usd 500) = true ∧
    multaPorContravencionValida (usd 501) = false := by decide

/-- La multa del Art. 47 está en dólares fijos. La del Art. 46 sube con el salario: el
de 2026 admite diecinueve veces el máximo del Art. 47. -/
theorem tope_fijo_y_tope_indexado :
    multaPorContravencionValida (usd 500) = true ∧
      multaAdministrativaValida 2026 (19 * usd 500) = true ∧
      multaPorContravencionValida (19 * usd 500) = false := by decide

/-! ## Art. 48: quién sanciona y en qué tiempo -/

/-- Quién impone y ejecuta la sanción. -/
inductive Ejecutor where
  | autoridadNominadora
  | contraloria
  deriving Repr, DecidableEq

/-- Art. 48: las sanciones "las ejecutará la correspondiente autoridad nominadora de la
institución del Estado, de la que dependa el servidor". Las impone y ejecuta la
Contraloría "cuando la indicada autoridad haya dejado de hacerlo, o cuando se hubieren
constituido en sujetos pasivos de la sanción, o cuando deba imponérselas a personas de
derecho privado o a terceros". -/
def quienEjecuta (nominadoraDejoDeHacerlo nominadoraEsLaSancionada esPrivadoOTercero : Bool) :
    Ejecutor :=
  if nominadoraDejoDeHacerlo || nominadoraEsLaSancionada || esPrivadoOTercero then .contraloria
  else .autoridadNominadora

/-- Nadie ejecuta su propia sanción: si la sancionada es la autoridad nominadora, la
ejecuta la Contraloría. -/
theorem nominadora_no_se_sanciona_sola (d t : Bool) : quienEjecuta d true t = .contraloria := by
  cases d <;> cases t <;> rfl

/-- Días de un trámite de sanción, en el calendario del COGEP. -/
structure TramiteDeSancion where
  notificacionDeLaDesviacion : Nat
  /-- Días que se dieron para la defensa. -/
  diasParaLaDefensa : Nat
  resolucion : Nat
  deriving Repr, DecidableEq

/-- Art. 48: se concede "el plazo improrrogable de hasta treinta días para que ejerza su
defensa. Vencido este plazo", la Contraloría emitirá su resolución "dentro del plazo de
sesenta días". Los sesenta corren desde que vence la defensa (I-2811). Fuera de ellos la
autoridad pierde la competencia, también para la multa (Resolución 13-2024). -/
def sancionResueltaATiempo (t : TramiteDeSancion) : Bool :=
  decide (t.diasParaLaDefensa ≤ 30) &&
    decide (t.notificacionDeLaDesviacion + t.diasParaLaDefensa < t.resolucion) &&
    enPlazo 60 (t.notificacionDeLaDesviacion + t.diasParaLaDefensa) t.resolucion

example : sancionResueltaATiempo ⟨0, 30, 90⟩ = true ∧
    sancionResueltaATiempo ⟨0, 30, 91⟩ = false ∧
    sancionResueltaATiempo ⟨0, 30, 30⟩ = false := by decide

/-- Ninguna sanción válida se resuelve más de noventa días después de notificar la
desviación, ni antes de que venza la defensa. -/
theorem maximo_noventa_dias (t : TramiteDeSancion) (h : sancionResueltaATiempo t = true) :
    t.resolucion ≤ t.notificacionDeLaDesviacion + 90 ∧
      t.notificacionDeLaDesviacion + t.diasParaLaDefensa < t.resolucion := by
  simp only [sancionResueltaATiempo, enPlazo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 48: para las sanciones que salen de los exámenes de auditoría "no será necesaria
la instauración de un sumario administrativo en la entidad empleadora". -/
def seSancionaSinSumario (provieneDeUnaAuditoria : Bool) : Bool := provieneDeUnaAuditoria

/-! ## Art. 49: impugnar la destitución -/

/-- Art. 49: la destitución se puede impugnar en lo contencioso administrativo "dentro del
término de treinta días contados desde el día siguiente al de la notificación con la
decisión de la sanción". -/
def dentroDelTerminoDelArt49 (cal : Calendario) (notificacion demanda : Nat) : Bool :=
  enTermino cal 30 notificacion demanda

/-- Término que aplica el modelo contra una destitución: los noventa días del Art. 306 del
COGEP para la acción subjetiva. El COGEP es posterior, es ley orgánica como la LOCGE y derogó lo
que se le opone (I-2812). -/
def demandaContraLaDestitucionOportuna (cal : Calendario) (notificacion demanda : Nat) : Bool :=
  demandaSubjetivaOportuna cal notificacion demanda

/-- Quien demanda dentro de los treinta días de la LOCGE también está dentro de los noventa
del COGEP: con cualquiera de las dos lecturas llega a tiempo. -/
theorem treinta_dias_es_lo_seguro (cal : Calendario) (n d : Nat)
    (h : dentroDelTerminoDelArt49 cal n d = true) :
    demandaContraLaDestitucionOportuna cal n d = true :=
  enTermino_mono_dias cal (by decide) h

/-- Con cinco días hábiles por semana y sin feriados, una demanda en el día 50 es tardía
según el Art. 49 y oportuna según el COGEP. -/
example : dentroDelTerminoDelArt49 (semanaHabil []) 0 50 = false ∧
    demandaContraLaDestitucionOportuna (semanaHabil []) 0 50 = true := by decide

/-! ## Art. 51: cobro de la multa -/

/-- Quién cobra la multa. -/
inductive Recaudador where
  | laEntidadALaQuePertenece
  | organismoDeRentas
  deriving Repr, DecidableEq

/-- Art. 51: las multas a servidores las cobra "la propia entidad, organismo o empresa a la
que pertenecen, mediante retención de las remuneraciones", o por la vía del Art. 57. Las
impuestas a personas naturales, representantes de personas jurídicas privadas "o a ex
servidores públicos, serán recaudadas directamente por el organismo encargado de la
determinación y recaudación de rentas". Desde 2017 el Art. 57 da el cobro solo a la
Contraloría; `ContraloriaCobro.lean` compara los dos (I-2813). -/
def recaudadorSegunArt51 (esServidorEnFunciones : Bool) : Recaudador :=
  if esServidorEnFunciones then .laEntidadALaQuePertenece else .organismoDeRentas

/-- Al dejar el cargo cambia quien cobra: ya no hay remuneración que retener. -/
example : recaudadorSegunArt51 true ≠ recaudadorSegunArt51 false := by decide

end LeyesEcuador.Contraloria
