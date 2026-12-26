import LeyesEcuador.FuncionLegislativa.LoflLeyes
import LeyesEcuador.COOTAD.SesionesGAD

/-!
# Consulta prelegislativa (Ley Orgánica de la Función Legislativa, Arts. 109.1 a 109.18)

Autor: Daniel Sánchez

Antes de dictar una ley que pueda afectar derechos colectivos, la Asamblea consulta
a las comunas, comunidades, pueblos y nacionalidades. El capítulo se agregó en el
R.O.-S. 326, 10-XI-2020, y mezcla términos, que corren en días hábiles, con plazos,
que corren en días de calendario. El módulo los cuenta por separado.
-/

namespace LeyesEcuador.FuncionLegislativa

/-! ## Arts. 109.3 a 109.7: cuándo y a quién -/

/-- Art. 109.3: a quiénes se consulta. -/
inductive ColectivoConsultado where
  | comunaOComunidad
  | puebloONacionalidadIndigena
  | puebloAfroecuatoriano
  | puebloMontubio
  | otro
  deriving Repr, DecidableEq

/-- Art. 109.3: son sujetos "las comunas, comunidades, pueblos y nacionalidades indígenas, el pueblo
afroecuatoriano y el pueblo montubio" que "podrían verse afectados en sus derechos colectivos por la
aplicación de una medida legislativa". -/
def esSujetoDeConsulta (c : ColectivoConsultado) (podriaAfectarSusDerechosColectivos : Bool) : Bool :=
  c != .otro && podriaAfectarSusDerechosColectivos

/-- Art. 109.7: si la comisión lo recomienda en su informe, el Pleno aprueba la consulta "por
mayoría simple de sus miembros"; si la comisión no encontró afectación, cualquier asambleísta puede
mocionarla y se aprueba "con el voto de la mayoría absoluta". La mayoría simple se cuenta sobre los
presentes (I-2603). -/
def apruebaConsulta (laComisionLaRecomienda : Bool) (votos presentes miembros : Nat) : Bool :=
  if laComisionLaRecomienda then mayoriaSimple votos presentes else absolutaLofl votos miembros

/-- La opinión de la comisión decide cuántos votos hacen falta: con 77 presentes, 40 votos ordenan
la consulta si la recomendó y no la ordenan si no vio afectación. El Art. 109.1 dice que la consulta
"será obligatoria", y el Art. 109.7 la deja a una votación. -/
theorem la_comision_decide_el_costo :
    apruebaConsulta true 40 77 151 = true ∧ apruebaConsulta false 40 77 151 = false := by decide

/-- Art. 109.1: el derecho es a ser consultados "antes de la adopción de una medida legislativa que
pueda afectar cualquiera de sus derechos colectivos". Art. 109.5: la consulta "se realizará antes de
la expedición de cualquier Ley que pueda afectar los derechos colectivos". Art. 109.4, numeral 2:
"no puede equipararse bajo ninguna circunstancia con la consulta previa, libre e informada, con la
consulta popular, ni con la consulta ambiental". Haber hecho otra de esas consultas no cuenta. -/
def puedeExpedirse (afectaDerechosColectivos consultaPrelegislativaHecha _otraConsultaHecha : Bool) : Bool :=
  !afectaDerechosColectivos || consultaPrelegislativaHecha

theorem otra_consulta_no_sirve (o : Bool) : puedeExpedirse true false o = false := rfl

/-! ## Arts. 109.8 a 109.15: fases -/

/-- Art. 109.8: "La consulta prelegislativa se desarrollará en las siguientes cuatro fases", en este
orden. -/
inductive FaseDeConsulta where
  | preparacion
  | convocatoriaEInscripcion
  | informacionYRealizacion
  | resultadosYCierre
  deriving Repr, DecidableEq

/-- La duración máxima de una fase: días hábiles y días de calendario. -/
structure Duracion where
  habiles : Nat
  calendario : Nat
  deriving Repr, DecidableEq

/-- Art. 109.9: "Dentro del término de cinco días" se entregan los temas. Art. 109.10: la
inscripción es "dentro del término de veinte días". Art. 109.11: los formularios se reciben "Dentro
del término de veinte días". Art. 109.12: los sobres se remiten "dentro del plazo de dos días" y se
compilan "dentro del plazo de siete días". Art. 109.13: las audiencias provinciales se hacen "dentro
del plazo máximo de los siguientes treinta días". Art. 109.14: la mesa nacional se convoca "con tres
días de anticipación" y tiene "una duración máxima de cinco días". Art. 109.15: el informe final se
hace "dentro del término de siete días". La ley no fija plazo para entregar la información oficial
impresa, desde cuya entrega corren los veinte días del Art. 109.11. -/
def duracionDe : FaseDeConsulta → Duracion
  | .preparacion => ⟨5, 0⟩
  | .convocatoriaEInscripcion => ⟨20, 0⟩
  | .informacionYRealizacion => ⟨20, 0⟩
  | .resultadosYCierre => ⟨7, 2 + 7 + 30 + 3 + 5⟩

def fases : List FaseDeConsulta :=
  [.preparacion, .convocatoriaEInscripcion, .informacionYRealizacion, .resultadosYCierre]

/-- Las cuatro fases suman 52 días hábiles y 47 días de calendario. -/
theorem consulta_52_habiles_y_47_de_calendario :
    (fases.map (fun f => (duracionDe f).habiles)).sum = 52 ∧
      (fases.map (fun f => (duracionDe f).calendario)).sum = 47 := by decide

/-- El Pleno ordena la consulta en el primer debate (Art. 109.7) y sus resultados van en el informe para
segundo debate (Art. 109.15). Aunque los días hábiles se contaran como si fueran de calendario, no cabe
sin prórroga en los noventa días del Art. 61. El Art. 58 libera de plazos a la consulta, pero solo de
los de ese artículo, que son los del informe para primer debate. -/
theorem consulta_no_cabe_en_noventa_dias :
    informeSegundoDebateATiempo (52 + 47) 0 = false ∧
      informeSegundoDebateATiempo (52 + 47) 9 = true := by decide

/-- Art. 109.13: a cada audiencia provincial van representantes "que no podrán ser más de tres por
cada entidad", con "por lo menos, una o un asambleísta perteneciente a la correspondiente comisión".
-/
def audienciaProvincialValida (representantesPorEntidad asambleistasDeLaComision : Nat) : Bool :=
  decide (representantesPorEntidad ≤ 3) && decide (1 ≤ asambleistasDeLaComision)

/-- Los gobiernos autónomos admiten uno menos: el Art. 325 del COOTAD permite hasta dos
representantes por organización. -/
theorem un_representante_mas_que_el_cootad :
    audienciaProvincialValida 3 1 = true ∧ COOTAD.representantesValidos 3 = false := by decide

/-- Qué pasa con cada resultado. -/
inductive DestinoDelResultado where
  | enElInformeYEnElArticulado
  | soloEnElInforme
  deriving Repr, DecidableEq

/-- Art. 109.15: el informe para segundo debate recoge "los consensos y disensos producto de la
consulta prelegislativa. Los consensos serán incorporados en el articulado del proyecto de ley." -/
def destinoDelResultado (hayConsenso : Bool) : DestinoDelResultado :=
  if hayConsenso then .enElInformeYEnElArticulado else .soloEnElInforme

/-- Art. 109.17: "los sobres con los resultados de la consulta prelegislativa se abrirán en sesión
de la comisión". -/
def aperturaDeSobresValida (enSesionDeLaComision : Bool) : Bool := enSesionDeLaComision

end LeyesEcuador.FuncionLegislativa
