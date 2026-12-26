import LeyesEcuador.Constitucion.Nacionalidad

/-!
# Ingreso y salida del país (Ley Orgánica de Movilidad Humana, Arts. 123 a 131)

Autor: Daniel Sánchez

Qué se pide para entrar o salir, quién se registra con doble nacionalidad, cuándo se impide salir a una persona
ecuatoriana y con qué autorización viajan niñas, niños y adolescentes.

El Código de la Niñez y Adolescencia regula la misma autorización de salida y no está formalizado en el proyecto. La
sentencia 71-23-IN/26 cambió el procedimiento judicial de salida para reasentamiento de niñas y niños refugiados con un
texto que se agrega a ese código; el Art. 130 de esta ley no cambió de palabras.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

open Constitucion

/-! ## Arts. 123 y 125: requisitos -/

/-- Lo que se comprueba en un punto de control migratorio oficial. -/
structure PasoPorControl where
  documentoValidoYVigente : Bool := true
  registrado : Bool := true
  visaRequerida : Bool := false
  visaVigente : Bool := false
  /-- Pertenece a un pueblo o nacionalidad transfronteriza. -/
  transfronteriza : Bool := false
  solicitaProteccionInternacional : Bool := false
  deriving DecidableEq, Repr

/-- Art. 123: son requisitos "Documento de viaje o documento de identificación válido y vigente", el registro y la visa
vigente cuando se exige. Art. 123: "Estos requisitos no serán considerados para las personas de los pueblos y
nacionalidades transfronterizos." -/
def cumpleRequisitosDePaso (p : PasoPorControl) : Bool :=
  p.transfronteriza || (p.documentoValidoYVigente && p.registrado && (!p.visaRequerida || p.visaVigente))

/-- Art. 125: "Las personas ecuatorianas tienen libertad de ingresar al territorio ecuatoriano sin restricción alguna."
A una persona ecuatoriana no se le niega la entrada aunque le falte un requisito (I-3122).

Art. 123: "Para los casos de protección internacional se considera lo dispuesto en esta Ley y los instrumentos internacionales
aplicables". Art. 137: "No serán aplicables las causales de inadmisión a las personas solicitantes de protección internacional", y
la falta de documento o de visa es una de esas causales. -/
def puedeIngresar (esEcuatoriana : Bool) (p : PasoPorControl) : Bool :=
  esEcuatoriana || p.solicitaProteccionInternacional || cumpleRequisitosDePaso p

/-- Con el pasaporte vencido entran la persona ecuatoriana y quien pide protección internacional; otra persona extranjera, no. -/
example : puedeIngresar true { documentoValidoYVigente := false } = true ∧
    puedeIngresar false { documentoValidoYVigente := false, solicitaProteccionInternacional := true } = true ∧
    puedeIngresar false { documentoValidoYVigente := false } = false := by decide

/-! ## Art. 126: registro con doble nacionalidad -/

/-- Art. 126: se registra con doble nacionalidad a quien entra con un documento extranjero que muestre su nacimiento en el
Ecuador, y a quienes nacieron en el exterior y "demuestren ser descendientes hasta el tercer grado de consanguinidad de
persona ecuatoriana". `gradoDelAscendiente` es el grado con el ascendiente ecuatoriano más cercano. -/
def seRegistraDobleNacionalidad (nacioEnEcuador : Bool) (gradoDelAscendiente : Option Nat) : Bool :=
  nacioEnEcuador || (gradoDelAscendiente.map (fun g => decide (1 ≤ g ∧ g ≤ 3))).getD false

/-- Si el ascendiente ecuatoriano nació en el Ecuador, a quien se registra así la Constitución la tiene por ecuatoriana por
nacimiento (Art. 7 de la Constitución). -/
theorem registrada_es_ecuatoriana (p : Persona)
    (h : seRegistraDobleNacionalidad p.nacioEnEcuador p.gradoAscendienteEcuador = true) :
    porNacimiento p = true := by
  unfold seRegistraDobleNacionalidad at h
  unfold porNacimiento
  cases hn : p.nacioEnEcuador
  · cases hg : p.gradoAscendienteEcuador with
    | none => simp [hn, hg] at h
    | some g =>
      simp [hn, hg] at h
      have h4 : g ≤ gradoMaximoArt7 := Nat.le_trans h.2 (by decide)
      simp [porAscendencia, h.1, h4]
  · simp

/-- La ley se queda corta frente a la Constitución, leída como en I-21: con el ascendiente en el cuarto grado, la persona es
ecuatoriana por nacimiento y el control migratorio no está obligado a registrarla así. -/
theorem cuarto_grado_sin_registro :
    porNacimiento { gradoAscendienteEcuador := some 4 } = true ∧
      seRegistraDobleNacionalidad false (some 4) = false := by decide

/-! ## Art. 128: impedimentos de salida -/

/-- Art. 128: se impide salir a una persona ecuatoriana por "Orden de la autoridad judicial competente", por "No contar con
una visa vigente para el caso de los países que lo requieran", por presentar "documentación falsificada o adulterada de
lo cual se dejará constancia en un informe motivado" o por los demás impedimentos que establezca la ley. -/
def impedidaDeSalir (ordenJudicial destinoPideVisa tieneVisa documentoFalso otroImpedimentoLegal : Bool) : Bool :=
  ordenJudicial || (destinoPideVisa && !tieneVisa) || documentoFalso || otroImpedimentoLegal

example : impedidaDeSalir false true false false false = true ∧ impedidaDeSalir false false false false false = false := by
  decide

/-! ## Arts. 129, 129A y 130: niñas, niños y adolescentes -/

/-- Con quién viaja una niña, niño o adolescente. -/
inductive Compania where
  /-- Con sus dos padres, sus tutores legales o quien ejerce la patria potestad. -/
  | quienesEjercenLaPatriaPotestad
  | unoDeLosPadres
  | solo
  | terceraPersona
  deriving DecidableEq, Repr

/-- Art. 129: entra sin autorización si va acompañado "de sus padres, de uno de ellos, de tutores legales o de quien ejerza
la patria potestad". Sin ellos, quien es extranjero necesita la autorización "de quien o quienes ejerzan la patria
potestad o de la autoridad competente en su respectivo país". -/
def ingresoConAutorizacionEnRegla (c : Compania) (autorizacion : Bool) : Bool :=
  match c with
  | .quienesEjercenLaPatriaPotestad | .unoDeLosPadres => true
  | .solo | .terceraPersona => autorizacion

/-- Resultado en el control migratorio de entrada. -/
inductive ResultadoDeIngreso where
  | ingresa
  | ingresaBajoProteccion
  deriving DecidableEq, Repr

/-- Art. 129A: quienes viajan sin compañía y sin autorización "no serán sujetos del proceso de inadmisión", y "las
autoridades de control migratorio deberán permitir su ingreso regular y registro". La niña o el niño "deberá ser puesto
bajo la protección de la autoridad competente según corresponda".

Art. 129: cuando la niña o el niño "sea ecuatoriano e ingrese sin acompañante, será asimismo puesto bajo la protección de la
autoridad competente", tenga o no autorización. -/
def ingresoDeNino (esEcuatoriano : Bool) (c : Compania) (autorizacion : Bool) : ResultadoDeIngreso :=
  if ingresoConAutorizacionEnRegla c autorizacion && !(esEcuatoriano && c == .solo) then .ingresa
  else .ingresaBajoProteccion

/-- El niño extranjero que llega solo con autorización entra sin más; el ecuatoriano, bajo protección. -/
example : ingresoDeNino false .solo true = .ingresa ∧ ingresoDeNino true .solo true = .ingresaBajoProteccion ∧
    ingresoDeNino false .solo false = .ingresaBajoProteccion ∧ ingresoDeNino false .unoDeLosPadres false = .ingresa := by
  decide

/-- Art. 130: salen "Acompañados de sus padres, tutores legales o quien ejerza la patria potestad, o con uno de sus padres
previa autorización notarial o judicial de quien no viaja con él"; y "Solos o con terceras personas previa autorización de
los padres, tutores o quienes ejerzan la patria potestad". Si no se puede obtener la autorización o hay desacuerdo,
"podrán acudir ante un juez competente y obtener una resolución al respecto".

Art. 130: quienes "ingresaron por motivos de turismo se sujetarán a los requisitos para su ingreso al país", los del Art. 129. -/
def puedeSalirNino (c : Compania) (autorizacion resolucionJudicial ingresoPorTurismo : Bool) : Bool :=
  resolucionJudicial ||
    if ingresoPorTurismo then ingresoConAutorizacionEnRegla c autorizacion
    else c == .quienesEjercenLaPatriaPotestad || autorizacion

/-- Para entrar basta uno de los padres; para salir, uno de los padres necesita la autorización del otro. -/
theorem salir_pide_mas_que_entrar :
    ingresoConAutorizacionEnRegla .unoDeLosPadres false = true ∧
      puedeSalirNino .unoDeLosPadres false false false = false := by decide

end LeyesEcuador.MovilidadHumana
