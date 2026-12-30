import LeyesEcuador.Basico

/-!
# La letra de cambio: forma, importe y firmas (Código de Comercio, Arts. 114, 115 y 119 a 123)

Autor: Daniel Sánchez

Qué debe contener la letra, qué se suple cuando falta, por cuánto vale y quién se obliga con su
firma. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-- Lo que la letra trae escrito. Los lugares son identificadores; `none` es que falta. -/
structure LetraEscrita where
  denominacion : Bool
  aLaOrdenExpresa : Bool
  /-- Orden incondicional de pagar una cantidad determinada. -/
  ordenIncondicional : Bool
  nombreDelGirado : Bool
  vencimientoIndicado : Bool
  lugarDePago : Option Nat
  lugarJuntoAlGirado : Option Nat
  beneficiario : Bool
  fechaDeEmision : Bool
  lugarDeEmision : Option Nat
  lugarJuntoAlGirador : Option Nat
  firmaDelGirador : Bool
  beneficiarioEligeLugar : Bool
  deriving Repr, DecidableEq

/-- Art. 114: "Las letras de cambio que no lleven la referida denominación, serán, sin embargo,
válidas, si contuvieren la indicación expresa de ser a la orden". -/
def llevaDenominacion (l : LetraEscrita) : Bool := l.denominacion || l.aLaOrdenExpresa

/-- Art. 115: "A falta de indicación especial, la localidad designada junto al nombre del girado se
considerará como el lugar en que habrá de efectuarse el pago y, al mismo tiempo, como el domicilio
del girado." -/
def lugarDePagoEfectivo (l : LetraEscrita) : Option Nat := l.lugarDePago.or l.lugarJuntoAlGirado

/-- Art. 115: la letra sin lugar de emisión "se considerará como suscrita en el lugar expresado
junto al nombre del girador." -/
def lugarDeEmisionEfectivo (l : LetraEscrita) : Option Nat :=
  l.lugarDeEmision.or l.lugarJuntoAlGirador

/-- Art. 114: "La letra de cambio contendrá:" la denominación, la orden incondicional, el girado, el
vencimiento, el lugar de pago, el beneficiario, la fecha y lugar de giro y la firma del girador.

Art. 115: sin alguna de ellas "no es válido como letra de cambio", salvo los casos que se suplen: sin
vencimiento es pagadera a la vista. Art. 115: "Es válida la letra de cambio en que se indique que el
beneficiario podrá elegir el lugar". -/
def valeComoLetra (l : LetraEscrita) : Bool :=
  llevaDenominacion l && l.ordenIncondicional && l.nombreDelGirado &&
    ((lugarDePagoEfectivo l).isSome || l.beneficiarioEligeLugar) && l.beneficiario &&
    l.fechaDeEmision &&
    (lugarDeEmisionEfectivo l).isSome && l.firmaDelGirador

/-- Art. 115: "La letra de cambio en la que no se indique el vencimiento será considerada como
pagadera a la vista." -/
def pagaderaALaVistaPorFaltaDeVencimiento (l : LetraEscrita) : Bool := !l.vencimientoIndicado

theorem el_vencimiento_no_anula (l : LetraEscrita) (b : Bool) :
    valeComoLetra { l with vencimientoIndicado := b } = valeComoLetra l := rfl

theorem sin_firma_no_es_letra (l : LetraEscrita) (h : l.firmaDelGirador = false) :
    valeComoLetra l = false := by
  simp [valeComoLetra, h]

example : valeComoLetra
    ⟨false, true, true, true, false, none, some 1, true, true, none, some 2, true, false⟩ =
      true := by
  decide

/-- Art. 119: la estipulación de intereses solo cabe en la letra pagadera a la vista o a cierto
plazo de vista; "En cualquier otra letra de cambio, esa estipulación será considerada como no
escrita. La tasa de interés deberá estar indicada en la letra." -/
def interesEstipuladoVale (aLaVistaOCiertoPlazoDeVista tasaIndicada : Bool) : Bool :=
  aLaVistaOCiertoPlazoDeVista && tasaIndicada

example : interesEstipuladoVale false true = false := by decide

/-- Art. 119: "Los intereses correrán desde la fecha de la emisión de la letra de cambio, a no ser
que en la misma esté indicada otra fecha." -/
def inicioDeLosIntereses (fechaDeEmision : Nat) (indicada : Option Nat) : Nat :=
  indicada.getD fechaDeEmision

example : inicioDeLosIntereses 10 none = 10 := rfl

/-- El menor de una lista no vacía de importes. -/
def sumaMenor : List Centavos → Option Centavos
  | [] => none
  | a :: as => some (as.foldl min a)

/-- Art. 120: "La letra de cambio cuyo monto esté escrito a la vez en letras y en cifras valdrá, en
caso de diferencia, por la suma escrita en letras. La letra de cambio cuyo monto esté escrito varias
veces ya sea en letras o en cifras no valdrá, en caso de diferencia, sino por la suma menor."
Con varias menciones, la menor se toma entre todas (I-4008). -/
def importeDeLaLetra (enLetras enCifras : List Centavos) : Option Centavos :=
  match enLetras, enCifras with
  | [p], [_] => some p
  | l, c => sumaMenor (l ++ c)

example : importeDeLaLetra [usd 500] [usd 900] = some (usd 500) := by decide
example : importeDeLaLetra [usd 500, usd 300] [] = some (usd 300) := by decide

/-- Art. 121: la firma de un incapaz, falsa o de persona ficticia "no
afectará la validez de las obligaciones contraídas por los demás signatarios." Las que no
obligan por otra razón siguen la misma regla y no se modelan. -/
def obligaLaFirma (capaz autentica real : Bool) : Bool := capaz && autentica && real

def firmasQueObligan (firmas : List (Bool × Bool × Bool)) : Nat :=
  (firmas.filter (fun f => obligaLaFirma f.1 f.2.1 f.2.2)).length

theorem la_firma_del_incapaz_no_arrastra (a r : Bool) (l : List (Bool × Bool × Bool)) :
    firmasQueObligan ((false, a, r) :: l) = firmasQueObligan l := by
  simp [firmasQueObligan, obligaLaFirma]

/-- Art. 122: quien firma en representación sin poder "quedará obligado personalmente según los
términos de la letra. Este artículo es aplicable al representante legal o voluntario que se haya
extralimitado en el uso de sus poderes." -/
def firmanteRespondePersonalmente (tienePoder seExtralimito : Bool) : Bool :=
  !tienePoder || seExtralimito

example : firmanteRespondePersonalmente true true = true := by decide

/-- Art. 123: "El girador garantiza la aceptación y el pago. Puede exonerarse de la garantía de la
aceptación, pero toda cláusula por la cual se exonere de la garantía del pago se estimará como no
escrita." Devuelve las garantías de aceptación y de pago. -/
def garantiasDelGirador (exoneraAceptacion _exoneraPago : Bool) : Bool × Bool :=
  (!exoneraAceptacion, true)

theorem el_girador_siempre_garantiza_el_pago (a b : Bool) : (garantiasDelGirador a b).2 = true :=
  rfl

end LeyesEcuador.CodigoComercio
