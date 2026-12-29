import LeyesEcuador.CodigoTrabajo.Prohibiciones
import LeyesEcuador.Constitucion.FuncionJudicial

/-!
# Trabajo a domicilio (Código del Trabajo, Arts. 271 a 284)

Autor: Daniel Sánchez

Quién es trabajador a domicilio y quién no (servicio doméstico, trabajo
familiar), quién es su empleador, el tope de las multas por obra defectuosa,
cómo decide la comisión que fija los sueldos, el pago íntegro del sueldo fijado
y cuándo el inspector debe visitar los locales.

Las lecturas que el texto no fija son I-154 y I-155 en
`docs/interpretaciones.md`. Sin regla que se pueda calcular: el Art. 277 (derogado en 2015); el Art. 280 (factores
para fijar los sueldos), el Art. 282 (publicación de las decisiones) y el
Art. 284 (aviso de enfermedad contagiosa).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Arts. 271 a 274: definiciones -/

/-- Art. 273: "Entiéndese por 'trabajo familiar' el que se realiza por persona
de una familia, bajo la dirección de uno de sus miembros, siempre que habiten
en la misma casa y no sean asalariados." -/
def esTrabajoFamiliar (personaDeLaFamilia bajoDireccionDeUnMiembro habitanLaMismaCasa
    asalariado : Bool) : Bool :=
  personaDeLaFamilia && bajoDireccionDeUnMiembro && habitanLaMismaCasa && !asalariado

/-- Art. 271: "Trabajo a domicilio es el que se ejecuta, habitual o
profesionalmente, por cuenta de establecimientos o empresas comerciales, en el
lugar de residencia del trabajador." Art. 272: las personas que se ocupan de
esta clase de trabajos se llaman "trabajadores a domicilio", "no estando
comprendidas en esta clasificación las que se dedican al servicio doméstico y
al trabajo familiar." -/
def esTrabajadorADomicilio (habitualOProfesional porCuentaDeEstablecimientoOEmpresa
    enSuResidencia servicioDomestico trabajoFamiliar : Bool) : Bool :=
  habitualOProfesional && porCuentaDeEstablecimientoOEmpresa && enSuResidencia &&
    !servicioDomestico && !trabajoFamiliar

/-- Quien hace trabajo familiar no es trabajador a domicilio, aunque trabaje en
su residencia. -/
theorem trabajo_familiar_no_es_a_domicilio (a b c d : Bool) :
    esTrabajadorADomicilio a b c d true = false := by
  simp [esTrabajadorADomicilio]

/-- Quien se dedica al servicio doméstico tampoco. -/
theorem servicio_domestico_no_es_a_domicilio (a b c f : Bool) :
    esTrabajadorADomicilio a b c true f = false := by
  simp [esTrabajadorADomicilio]

/-- Art. 274: "Es indiferente que suministren o no los materiales y útiles o que
fijen el salario a destajo, por obra o en otra forma." Es empleador quien da o
encarga el trabajo, sin importar esas dos circunstancias. -/
def esEmpleadorDelTrabajoADomicilio (daOEncargaTrabajo _suministraMateriales _fijaElSalarioADestajo :
    Bool) : Bool :=
  daOEncargaTrabajo

/-- Suministrar o no los materiales no cambia quién es empleador. -/
theorem materiales_no_cambian_al_empleador (e m₁ m₂ s₁ s₂ : Bool) :
    esEmpleadorDelTrabajoADomicilio e m₁ s₁ = esEmpleadorDelTrabajoADomicilio e m₂ s₂ := rfl

/-! ## Art. 278: multas -/

/-- Art. 278: "Ninguna multa será mayor a la sexta parte de la remuneración
pagada por ella." La multa máxima por obra defectuosa es la sexta parte de la
remuneración pagada por la obra (I-154). -/
def multaMaximaPorObraDefectuosa (remuneracionDeLaObra : Centavos) : Centavos :=
  remuneracionDeLaObra / 6

/-- La multa válida no pasa de la sexta parte. -/
def multaPorObraDefectuosaValida (remuneracionDeLaObra multa : Centavos) : Bool :=
  decide (multa ≤ multaMaximaPorObraDefectuosa remuneracionDeLaObra)

example : multaPorObraDefectuosaValida (usd 60) (usd 10) = true := by decide

example : multaPorObraDefectuosaValida (usd 60) (usd 11) = false := by decide

/-- La multa máxima nunca pasa de la remuneración. -/
theorem multa_maxima_le (r : Nat) : multaMaximaPorObraDefectuosa r ≤ r := by
  unfold multaMaximaPorObraDefectuosa
  exact Nat.div_le_self r 6

/-- La multa del Art. 278 puede pasar del diez por ciento de la remuneración que
el Art. 44, literal b), deja retener por multas: con una remuneración de US$ 60,
la multa máxima de US$ 10 es la sexta parte (16,6 %) y la retención válida del
Art. 44 es de US$ 6 (I-154). -/
theorem multa_art278_supera_la_retencion_del_art44 :
    multaMaximaPorObraDefectuosa (usd 60) = usd 10 ∧
      retencionPorMultasValida (usd 60) (usd 10) = false := by
  decide

/-! ## Art. 279: decisión de la comisión -/

/-- Art. 279: "Las decisiones se tomarán por mayoría de votos de los miembros
presentes de la comisión y, en caso de empate, decidirá el presidente." Con
más votos a favor que en contra se aprueba; con empate, decide el voto del
presidente; con menos, se rechaza (I-155). -/
def decisionDeLaComision (afirmativos contrarios : Nat) (votoDelPresidente : Bool) : Bool :=
  if afirmativos = contrarios then votoDelPresidente else mayoriaSimple afirmativos contrarios

/-- Sin empate, el presidente no cambia el resultado. -/
theorem sin_empate_decide_la_mayoria (a c : Nat) (h : a ≠ c) (p₁ p₂ : Bool) :
    decisionDeLaComision a c p₁ = decisionDeLaComision a c p₂ := by
  simp [decisionDeLaComision, h]

/-- Con empate, decide el presidente. -/
theorem empate_decide_el_presidente (n : Nat) (p : Bool) : decisionDeLaComision n n p = p := by
  simp [decisionDeLaComision]

/-! ## Arts. 281 y 283 -/

/-- Art. 281: los sueldos "fijados por la comisión deberán ser pagados
íntegramente al trabajador, sin ninguna deducción para retribución del
empresario, contratista, etc." El pago es válido si se paga al menos lo fijado
y no se descuenta nada para el empresario o el contratista. -/
def pagoIntegroDelSueldoFijado (fijado pagado deduccionParaElEmpresario : Centavos) : Bool :=
  decide (fijado ≤ pagado) && decide (deduccionParaElEmpresario = 0)

example : pagoIntegroDelSueldoFijado (usd 100) (usd 100) 0 = true := by decide

example : pagoIntegroDelSueldoFijado (usd 100) (usd 90) (usd 10) = false := by decide

/-- Art. 283, numeral 3: al inspector le corresponde "Practicar inspecciones
periódicas a los locales en donde se realice el trabajo a domicilio cuando
aparezca que laboran juntos más de cinco obreros." -/
def inspeccionPeriodicaObligatoria (obrerosQueLaboranJuntos : Nat) : Bool :=
  decide (5 < obrerosQueLaboranJuntos)

example : inspeccionPeriodicaObligatoria 5 = false := by decide

example : inspeccionPeriodicaObligatoria 6 = true := by decide

/-! ## Arts. 275 y 276: registro y libreta -/

/-- Lo que el Art. 275 manda anotar de cada trabajador. -/
structure RegistroADomicilio where
  nombreYApellido : Bool
  domicilio : Bool
  calidadYNaturalezaDeLaObra : Bool
  remuneracion : Bool

/-- Art. 275: el empleador lleva un registro "en el que anotará el nombre y apellido de los trabajadores, su domicilio, la calidad y naturaleza de la obra encomendada y la remuneración que han de percibir." -/
def registroADomicilioCompleto (r : RegistroADomicilio) : Bool :=
  r.nombreYApellido && r.domicilio && r.calidadYNaturalezaDeLaObra && r.remuneracion

/-- Lo que el Art. 276 manda anotar en la libreta al entregar el material. -/
structure LibretaDeTrabajo where
  generoYCalidad : Bool
  fechaDeEntrega : Bool
  plazo : Bool
  precio : Bool
  valorDeLoEntregado : Bool
  condicionesPorPerdida : Bool
  hayFiador : Bool
  datosDelFiador : Bool

/-- Art. 276: es obligación del empleador entregar "una libreta en que conste el género y calidad de la obra, la fecha de entrega, el plazo para la confección, el precio estipulado y el valor de las cosas entregadas." El fiador se anota "si lo hubiere". -/
def libretaADomicilioCompleta (l : LibretaDeTrabajo) : Bool :=
  l.generoYCalidad && l.fechaDeEntrega && l.plazo && l.precio && l.valorDeLoEntregado
    && l.condicionesPorPerdida && (!l.hayFiador || l.datosDelFiador)

end LeyesEcuador.CodigoTrabajo
