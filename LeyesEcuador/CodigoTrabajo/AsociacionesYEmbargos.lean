import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.Sindicatos

/-!
# Registro, afiliación y directivas de las asociaciones; embargos laborales (Código del Trabajo, Arts. 442, 445, 446, 448, 449, 462, 493 y 494)

Autor: Daniel Sánchez

Desde cuándo valen los actos de un sindicato, cuándo se niega el registro, qué acompaña a una
reforma de estatutos, quién es socio, quién dirige y cuándo rinde cuentas. Al final, el embargo que
ordena la autoridad del trabajo frente a otro anterior. Los números del sindicato y del comité están
en `Sindicatos.lean`.

Las lecturas que el texto no fija son I-1812 e I-1813 en `docs/interpretaciones.md`. Un año tiene
365 días (I-02).
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Arts. 442, 445 y 446: registro y estatutos -/

/-- Art. 442: si la asociación "ha realizado actos jurídicos antes de su inscripción en el registro
y luego de la remisión de los documentos de que trata el artículo siguiente, el efecto de la
inscripción se retrotrae a la fecha de la celebración de dichos actos jurídicos". Día desde el que la
asociación tiene personería para un acto; el acto anterior a la remisión no se beneficia (I-1812).
Los días se cuentan sobre una misma escala. -/
def personeriaParaElActo (acto remision inscripcion : Nat) : Nat :=
  if remision ≤ acto ∧ acto < inscripcion then acto else inscripcion

/-- El acto está cubierto si la personería ya existía ese día. -/
def actoCubierto (acto remision inscripcion : Nat) : Bool :=
  personeriaParaElActo acto remision inscripcion ≤ acto

/-- Una vez inscrita la asociación, quedan cubiertos todos los actos desde la remisión de los
documentos, y solo esos. -/
theorem cubierto_desde_la_remision (a r i : Nat) (h : r ≤ i) :
    actoCubierto a r i = true ↔ r ≤ a := by
  unfold actoCubierto personeriaParaElActo
  simp only [decide_eq_true_eq]
  split <;> omega

/-- Art. 445: "Si los estatutos contuvieren disposiciones contrarias a la Constitución Política de la
República o a las leyes, el Ministro de Trabajo y Empleo dispondrá que no se registre la asociación
profesional o sindicato". Es la única causa de negativa que da el artículo. -/
def seNiegaElRegistro (contrariosALaConstitucion contrariosALaLey : Bool) : Bool :=
  contrariosALaConstitucion || contrariosALaLey

/-- Una negativa comunicada después de los treinta días del Art. 444 llega tarde: la personería ya
está reconocida de hecho. -/
theorem negativa_tardia_no_impide_la_personeria (dias : Nat) (h : 30 < dias) :
    personeriaReconocidaDeHecho (some dias) = true := by
  simp [personeriaReconocidaDeHecho, h]

/-- Art. 446: "Toda modificación de los estatutos será aprobada por la asamblea general de la
asociación profesional o sindicato, el mismo que remitirá tres copias de dicha reforma al Ministerio
de Trabajo y Empleo, con la certificación de las sesiones" en que se discutió y aprobó. -/
def reformaDeEstatutosCompleta (aprobadaPorLaAsamblea certificaLasSesiones : Bool) (copias : Nat) :
    Bool :=
  aprobadaPorLaAsamblea && certificaLasSesiones && 3 ≤ copias

example : reformaDeEstatutosCompleta true true 2 = false := by decide
example : reformaDeEstatutosCompleta true true 3 = true := by decide

/-! ## Arts. 448, 449 y 462: socios y directiva -/

/-- Art. 448: "Para pertenecer a cualquier asociación legalmente constituida es indispensable que
conste por escrito la declaración expresa de que se quiere integrar a tal asociación." Y "Carecen de
valor legal las disposiciones estatutarias" que presumen la voluntad de los socios. -/
def esSocio (declaracionEscrita _losEstatutosPresumenLaAfiliacion : Bool) : Bool :=
  declaracionEscrita

/-- Un estatuto que presume la afiliación no hace socio a nadie. -/
theorem la_afiliacion_no_se_presume : esSocio false true = false := rfl

/-- Art. 449: las directivas "deberán estar integradas únicamente por trabajadores propios de la
empresa a la cual pertenezcan". Cada elemento dice si un directivo es trabajador de la empresa. -/
def directivaSoloDeLaEmpresa (sonTrabajadoresDeLaEmpresa : List Bool) : Bool :=
  sonTrabajadoresDeLaEmpresa.all id

/-- Un solo directivo ajeno a la empresa invalida la integración, aunque sea secretario o síndico. -/
theorem un_ajeno_invalida_la_directiva (l : List Bool) (h : false ∈ l) :
    directivaSoloDeLaEmpresa l = false := by
  simp only [directivaSoloDeLaEmpresa, List.all_eq_false]
  exact ⟨false, h, by simp⟩

/-- Art. 462, numeral 1: los contratos colectivos "deberán ser aprobados por el comité en asamblea
general". La directiva suscribe solo los aprobados. -/
def directivaPuedeSuscribir (aprobadoEnAsambleaGeneral : Bool) : Bool := aprobadoEnAsambleaGeneral

/-- Art. 462, numeral 5: la directiva debe "Responder y rendir cuentas ante la asamblea general de
trabajadores, de manera anual, por el uso y administración de los fondos del Comité". Días desde la
última rendición de cuentas. -/
def rendicionDeCuentasAlDia (diasDesdeLaUltima : Nat) : Bool := diasDesdeLaUltima ≤ 365

example : rendicionDeCuentasAlDia 366 = false := by decide

/-! ## Arts. 493 y 494: el embargo laboral frente a otro anterior -/

/-- El embargo que ya pesaba sobre el bien. -/
inductive EmbargoAnterior where
  | alimentosLegales
  | otroJuicioNoLaboral
  | juicioLaboral
  deriving Repr, DecidableEq

/-- Art. 493: si se ordena "el embargo de bienes que ya estuviesen embargados por providencia dictada
en un juicio no laboral, exceptuado el de alimentos legales, se cancelará el embargo anterior y se
efectuará el ordenado por el funcionario del trabajo". El artículo no cancela un embargo de otro
juicio laboral. -/
def cancelaElEmbargoAnterior : EmbargoAnterior → Bool
  | .otroJuicioNoLaboral => true
  | _ => false

/-- El crédito de alimentos resiste al embargo laboral. -/
theorem alimentos_resisten : cancelaElEmbargoAnterior .alimentosLegales = false := rfl

/-- Art. 493: "el acreedor cuyo embargo se canceló conservará el derecho de presentarse como
tercerista". -/
def puedePresentarseComoTercerista (e : EmbargoAnterior) : Bool := cancelaElEmbargoAnterior e

/-- Art. 494: el registrador "que no cancelare la inscripción del embargo anterior, cuando se trate
de inmuebles, y no inscribiere el embargo ordenado por el funcionario del trabajo, será destituido".
La destitución pide las dos omisiones (I-1813). -/
def seDestituyeAlRegistrador (esInmueble canceloElAnterior inscribioElNuevo : Bool) : Bool :=
  esInmueble && !canceloElAnterior && !inscribioElNuevo

theorem registrador_que_cumple_no_se_destituye (i : Bool) :
    seDestituyeAlRegistrador i true true = false := by
  cases i <;> rfl

end LeyesEcuador.CodigoTrabajo
