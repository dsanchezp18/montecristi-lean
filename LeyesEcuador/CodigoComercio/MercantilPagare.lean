import LeyesEcuador.Basico

/-!
# El pagaré a la orden (Código de Comercio, Arts. 187 a 190)

Autor: Daniel Sánchez

Qué debe contener el pagaré, qué se suple, qué reglas de la letra se le aplican y cómo se obliga el
suscriptor. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

structure PagareEscrito where
  denominacion : Bool
  aLaOrdenExpresa : Bool
  /-- Promesa incondicional de pagar una suma determinada. -/
  promesaIncondicional : Bool
  vencimientoIndicado : Bool
  lugarDePago : Option Nat
  beneficiario : Bool
  fechaDeSuscripcion : Bool
  lugarDeEmision : Option Nat
  lugarJuntoAlSuscriptor : Option Nat
  firma : Bool
  deriving Repr, DecidableEq

/-- Art. 188: el pagaré sin lugar de emisión "se considerará suscrito en el lugar designado al lado
del nombre del suscriptor." -/
def lugarDeEmisionDelPagare (p : PagareEscrito) : Option Nat :=
  p.lugarDeEmision.or p.lugarJuntoAlSuscriptor

/-- Art. 188: "A falta de indicación especial, el lugar de emisión del documento se considerará como
lugar del pago y, al propio tiempo, como lugar del domicilio del suscriptor." -/
def lugarDePagoDelPagare (p : PagareEscrito) : Option Nat :=
  p.lugarDePago.or (lugarDeEmisionDelPagare p)

/-- Art. 187: "Los pagarés que no llevaren la referida denominación serán, sin embargo, válidos, si
contuvieren la indicación expresada de ser a la orden". Art. 188: sin una enunciación "no valdrá como
pagaré a la orden, salvo en los casos determinados por los incisos que siguen". El literal b del Art.
187 es la excepción del literal a, no un requisito aparte (I-4015). -/
def valeComoPagare (p : PagareEscrito) : Bool :=
  (p.denominacion || p.aLaOrdenExpresa) && p.promesaIncondicional &&
    (lugarDePagoDelPagare p).isSome && p.beneficiario && p.fechaDeSuscripcion &&
    (lugarDeEmisionDelPagare p).isSome && p.firma

theorem el_vencimiento_no_anula_el_pagare (p : PagareEscrito) (b : Bool) :
    valeComoPagare { p with vencimientoIndicado := b } = valeComoPagare p := rfl

/-- Art. 188: "El pagaré cuyo vencimiento no estuviere indicado, se considerará como pagadero a la
vista." -/
def pagareALaVista (p : PagareEscrito) : Bool := !p.vencimientoIndicado

/-- Art. 186 y Art. 187 f: sin el nombre del beneficiario no vale, aunque el Art. 186 admita el
pagaré al portador (I-4016). -/
theorem sin_beneficiario_no_vale (p : PagareEscrito) (h : p.beneficiario = false) :
    valeComoPagare p = false := by
  simp [valeComoPagare, h]

example : valeComoPagare ⟨true, false, true, false, none, true, true, none, some 3, true⟩ = true := by
  decide

/-- Materias de la letra de cambio que se mencionan para el pagaré. -/
inductive MateriaDeLaLetra where
  | endoso
  | aval
  | vencimiento
  | pago
  | recursosPorFaltaDePago
  | copias
  | falsificacionesYAlteraciones
  | prescripcion
  | feriadosYPlazos
  | conflictosDeLeyes
  | domicilio
  | intereses
  | diferenciasDeImporte
  | firmaDeIncapazOSinPoder
  | aceptacion
  | recursosPorFaltaDeAceptacion
  deriving Repr, DecidableEq

/-- Art. 189: "Son aplicables al pagaré, en cuanto no sean incompatibles con la naturaleza de este
documento, las disposiciones relativas a la letra de cambio, que se refieren:" al endoso, el aval, el
vencimiento, el pago, los recursos por falta de pago y las demás que enumera. -/
def seAplicaAlPagare : MateriaDeLaLetra → Bool
  | .aceptacion | .recursosPorFaltaDeAceptacion => false
  | _ => true

example : seAplicaAlPagare .aceptacion = false := rfl
example : seAplicaAlPagare .prescripcion = true := rfl

/-- Art. 190: "El suscriptor de un pagaré se obliga del mismo modo que el aceptante de una letra de
cambio." A cierto plazo de vista se presenta al visto bueno; "El plazo de vista correrá desde la fecha
del visto bueno firmado por el suscriptor en el pagaré." Si lo niega, desde el protesto. -/
def inicioDelPlazoDeVista (vistoBueno protesto : Option Nat) : Option Nat := vistoBueno.or protesto

example : inicioDelPlazoDeVista none (some 8) = some 8 := rfl

end LeyesEcuador.CodigoComercio
