import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.Sanciones

/-!
# Libertad de trabajo, comisiones de riesgos y control de la seguridad (Código del Trabajo, Arts. 3, 404 a 406, 408, 414, 425, 435 y 436)

Autor: Daniel Sánchez

Cuándo se puede obligar a alguien a trabajar, qué comisión califica los riesgos del trabajo y con
cuántos miembros, quién paga la protección de la vista, cuándo vuelve a funcionar una máquina
paralizada, y qué hace falta para multar o cerrar un local.

La lectura que el texto no fija es I-1811 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 3: libertad de trabajo -/

/-- Art. 3: "Ninguna persona podrá ser obligada a realizar trabajos gratuitos, ni remunerados que no
sean impuestos por la ley, salvo los casos de urgencia extraordinaria o de necesidad de inmediato
auxilio." -/
def puedeSerObligadoATrabajar (remunerado impuestoPorLaLey urgenciaOAuxilio : Bool) : Bool :=
  urgenciaOAuxilio || (remunerado && impuestoPorLaLey)

/-- Sin urgencia, ni la ley puede imponer un trabajo gratuito. -/
theorem sin_urgencia_no_hay_trabajo_gratuito (ley : Bool) :
    puedeSerObligadoATrabajar false ley false = false := rfl

/-- Pagar el trabajo no permite imponerlo: hace falta la ley. -/
theorem pagar_no_basta_para_obligar (r : Bool) :
    puedeSerObligadoATrabajar r false false = false := by
  cases r <;> rfl

/-! ## Arts. 404 a 406 y 408: comisiones calificadoras de riesgos -/

/-- Las tres clases de comisión. -/
inductive ComisionDeRiesgos where
  | central
  | calificadora
  | especial
  deriving Repr, DecidableEq

/-- Art. 408: "En Quito, Guayaquil, Cuenca y Ambato funcionarán comisiones centrales de
calificación". Art. 404: hay comisión calificadora "En los lugares en que el Ministerio de Trabajo y
Empleo creyere conveniente". Art. 406: "En los lugares en que no hubiere Comisión Calificadora, se
constituirá una comisión especial". En las cuatro ciudades actúa la central (I-1811). -/
def comisionQueActua (enCiudadConComisionCentral elMinisterioCreoUna : Bool) : ComisionDeRiesgos :=
  if enCiudadConComisionCentral then .central
  else if elMinisterioCreoUna then .calificadora
  else .especial

/-- Cuántos miembros tiene como mínimo. Art. 404: el inspector o un delegado, "de un médico del
Instituto Ecuatoriano de Seguridad Social, y de un médico municipal". Art. 408: el Director
Regional, el del Departamento Médico "y por un profesional médico del Departamento de Seguridad e
Higiene del Trabajo". Art. 406: la especial se compone "por uno o más facultativos o personas
entendidas en la materia de la reclamación". -/
def miembrosMinimos : ComisionDeRiesgos → Nat
  | .central | .calificadora => 3
  | .especial => 1

/-- Siempre hay una comisión que informe, con un miembro por lo menos. -/
theorem siempre_hay_comision (c m : Bool) : 1 ≤ miembrosMinimos (comisionQueActua c m) := by
  cases c <;> cases m <;> decide

/-- Art. 405: el informe de la comisión "será la base para determinar la responsabilidad del
empleador". Pero "En caso de muerte bastará el informe del médico que atendió al paciente". -/
def hayBaseParaDeterminarResponsabilidad (muerte informeDeLaComision informeDelMedico : Bool) :
    Bool :=
  informeDeLaComision || (muerte && informeDelMedico)

/-- Si el trabajador vive, el informe de su médico no reemplaza al de la comisión. -/
theorem en_vida_hace_falta_la_comision (m : Bool) :
    hayBaseParaDeterminarResponsabilidad false false m = false := rfl

/-! ## Art. 414: protección de la vista -/

/-- Quién paga los medios de protección. -/
inductive PagaLaProteccion where
  | trabajador
  | empleador
  deriving Repr, DecidableEq

/-- Art. 414: los trabajadores expuestos a perder la vista, "si lo hicieren independientemente,
deberán usar, por su cuenta, medios preventivos adecuados. Si trabajaren por cuenta de un empleador,
será asimismo obligatorio dotarles de ellos". -/
def pagaLaProteccionDeLaVista (porCuentaDeUnEmpleador : Bool) : PagaLaProteccion :=
  if porCuentaDeUnEmpleador then .empleador else .trabajador

theorem en_relacion_de_dependencia_paga_el_empleador :
    pagaLaProteccionDeLaVista true = .empleador := rfl

/-! ## Art. 425: máquinas peligrosas -/

/-- Art. 425: si el empleador no repara, la autoridad "ordenará la paralización de dicha máquina"; y
"después de cerciorarse de que el funcionamiento no ofrece peligro, permitirá que la máquina
continúe su trabajo". Una máquina sin orden de paralización funciona si no ofrece peligro; la
paralizada, solo cuando la autoridad comprobó la reparación. -/
def maquinaPuedeFuncionar (ofrecePeligro ordenDeParalizacion autoridadComprobo : Bool) : Bool :=
  !ofrecePeligro && (!ordenDeParalizacion || autoridadComprobo)

/-- Reparar la máquina no levanta la orden: falta que la autoridad lo compruebe. -/
theorem reparada_sin_comprobar_sigue_parada : maquinaPuedeFuncionar false true false = false := rfl

/-! ## Arts. 435 y 436: multas y cierre de locales -/

/-- Art. 435: la autoridad atiende las reclamaciones, "prevendrán a los remisos, y en caso de
reincidencia o negligencia, impondrán multas de conformidad con lo previsto en el artículo 628 de
este Código". La primera vez solo se previene. Da la multa más alta posible de la Dirección
Regional. -/
def multaMaximaPorSeguridad (transgrede reincidencia negligencia : Bool) : Centavos :=
  if transgrede && (reincidencia || negligencia) then multaMaximaDirectorRegional else 0

/-- Una primera falta sin negligencia no lleva multa. -/
theorem primera_falta_solo_se_previene : multaMaximaPorSeguridad true false false = 0 := rfl

example : multaMaximaPorSeguridad true true false = usd 200 := by decide

/-- Art. 436: el Ministerio puede suspender labores o cerrar los lugares "en los que se atentare o
afectare a la salud y seguridad e higiene de los trabajadores, o se contraviniere a las medidas de
seguridad e higiene dictadas". Y "Tal decisión requerirá dictamen previo del Jefe del Departamento de
Seguridad e Higiene del Trabajo." -/
def puedeCerrarseElLocal (afectaLaSalud contravieneLasMedidas dictamenPrevio : Bool) : Bool :=
  dictamenPrevio && (afectaLaSalud || contravieneLasMedidas)

/-- Sin el dictamen previo no hay cierre, por grave que sea la falta. -/
theorem sin_dictamen_no_hay_cierre (a c : Bool) : puedeCerrarseElLocal a c false = false := rfl

end LeyesEcuador.CodigoTrabajo
