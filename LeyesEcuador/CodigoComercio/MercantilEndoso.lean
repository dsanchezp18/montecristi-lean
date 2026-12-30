import LeyesEcuador.Basico

/-!
# El endoso de la letra de cambio (Código de Comercio, Arts. 124 a 133)

Autor: Daniel Sánchez

Cómo se endosa, qué excepciones pasan con el endoso, quién es portador legítimo y qué efectos
tiene el endoso tardío. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-- Efecto con el que se transmite la letra. -/
inductive EfectoDeTransmision where
  | endoso
  | cesionOrdinaria
  deriving Repr, DecidableEq

/-- Art. 124: toda letra es transmisible por endoso, pero con las palabras no a la orden "el
documento sólo será transmisible en la forma y con los efectos de una cesión ordinaria." -/
def efectoSegunClausula (noALaOrden : Bool) : EfectoDeTransmision :=
  if noALaOrden then .cesionOrdinaria else .endoso

example : efectoSegunClausula false = .endoso := rfl

structure EndosoEscrito where
  condicionado : Bool
  parcial : Bool
  alPortador : Bool
  enLaLetraOAdherido : Bool
  firmado : Bool
  deriving Repr, DecidableEq

/-- Art. 125: "El endoso parcial será nulo. Será igualmente nulo el endoso con la leyenda"
al portador.

Art. 126: el endoso deberá constar en la letra o en un documento adherido o anexo y "Deberá ser
firmado física o electrónicamente por el endosante." -/
def endosoValido (e : EndosoEscrito) : Bool :=
  !e.parcial && !e.alPortador && e.enLaLetraOAdherido && e.firmado

/-- Art. 125: "El endoso deberá ser incondicional. Toda condición a la cual esté subordinado se
reputará como no escrita." La condición no cambia la validez. -/
theorem la_condicion_no_anula (e : EndosoEscrito) (b : Bool) :
    endosoValido { e with condicionado := b } = endosoValido e := rfl

theorem endoso_parcial_nulo (e : EndosoEscrito) (h : e.parcial = true) : endosoValido e = false := by
  simp [endosoValido, h]

/-- Lo que puede hacer el portador con un endoso en blanco. -/
inductive OpcionEnBlanco where
  | llenarElBlanco
  | endosarEnBlanco
  | entregarSinLlenar
  deriving Repr, DecidableEq

/-- Art. 127: "Si el endoso estuviere en blanco el portador podrá:" llenar el blanco, endosar a su
vez en blanco o entregar la letra sin llenarlo ni endosarla. -/
def opcionesDelPortador (enBlanco : Bool) : List OpcionEnBlanco :=
  if enBlanco then [.llenarElBlanco, .endosarEnBlanco, .entregarSinLlenar] else []

example : (opcionesDelPortador true).length = 3 := rfl

/-- Art. 128: el endosante es, salvo cláusula en contrario, garante de la aceptación y el pago.
"Podrá prohibir un nuevo endoso. En tal caso, no estará obligado a la garantía con las personas a
quienes se endosare ulteriormente la letra." -/
def endosanteGarantiza (clausulaSinGarantia prohibioNuevoEndoso tenedorEsPosterior : Bool) : Bool :=
  !clausulaSinGarantia && !(prohibioNuevoEndoso && tenedorEsPosterior)

example : endosanteGarantiza false true true = false := by decide
example : endosanteGarantiza false true false = true := by decide

/-- Art. 129: el poseedor es portador legítimo "si justifica su derecho por una serie no
interrumpida de endosos, aun cuando el último de ellos sea en blanco." Cada endoso no testado es un
par de endosante y endosatario; `none` es el endoso en blanco, que habilita al firmante siguiente.
Solo comprueba que la serie encadena; que el poseedor sea el último endosatario se mira aparte. -/
def serieNoInterrumpida (actual : Nat) : List (Nat × Option Nat) → Bool
  | [] => true
  | (endosante, endosatario) :: resto =>
      decide (endosante = actual) &&
        match endosatario, resto with
        | some b, _ => serieNoInterrumpida b resto
        | none, [] => true
        | none, (s, _) :: _ => serieNoInterrumpida s resto

example : serieNoInterrumpida 0 [(0, some 1), (1, none), (7, some 2)] = true := by decide
example : serieNoInterrumpida 0 [(0, some 1), (2, some 3)] = false := by decide

/-- Art. 129: el portador legítimo no está obligado a entregar la letra de la que otro fue
desposeído "sino en caso de haberla adquirido de mala fe o si, al adquirirla, hubiere incurrido en
culpa grave." -/
def debeEntregarLaLetra (justificaSuDerecho malaFe culpaGrave : Bool) : Bool :=
  !justificaSuDerecho || malaFe || culpaGrave

example : debeEntregarLaLetra true false false = false := by decide

/-- Art. 130: el demandado no opone al portador las excepciones fundadas en sus relaciones
personales con el girador o portadores anteriores, "a no ser que la transmisión de la letra hubiere
sido el resultado de un acuerdo fraudulento." -/
def oponeExcepcionesPersonalesDeAnteriores (acuerdoFraudulento : Bool) : Bool := acuerdoFraudulento

inductive FormulaDelEndoso where
  | plena
  | enProcuracion
  | enGarantia
  deriving Repr, DecidableEq

/-- Art. 131: con un endoso en procuración el portador ejerce todos los derechos, "pero sólo podrá
endosarla a título de procuración."

Art. 132: con un endoso en garantía ejerce todos los derechos, "pero el endoso hecho por él, sólo
será válido en calidad de procuración." -/
def puedeEndosarCon (recibido dado : FormulaDelEndoso) : Bool :=
  match recibido with
  | .plena => true
  | .enProcuracion => dado == .enProcuracion
  | .enGarantia => dado == .enProcuracion

/-- De quién puede el obligado tomar las excepciones contra el portador. -/
structure Excepciones where
  delEndosante : Bool
  delPortadorContraElEndosante : Bool
  deriving Repr, DecidableEq

/-- Art. 131: en procuración "los obligados sólo podrán invocar contra el portador las excepciones
que podrían oponerse al endosante."

Art. 132: en garantía los obligados no pueden invocar las excepciones de sus relaciones personales
con el endosante, "a no ser que el endoso fuere el resultado de un acuerdo fraudulento." -/
def puedeOponerExcepcionDelEndosante (f : FormulaDelEndoso) (fraude : Bool) : Bool :=
  match f with
  | .enProcuracion => true
  | .enGarantia => fraude
  | .plena => fraude

/-- Art. 131: el mandato del endoso en procuración "no se extingue por la muerte del mandante o por
su incapacidad sobreviniente". -/
def procuracionSubsiste (_mandanteMurio _mandanteIncapaz : Bool) : Bool := true

theorem el_endoso_en_garantia_no_da_dominio : puedeEndosarCon .enGarantia .plena = false := rfl
example : puedeOponerExcepcionDelEndosante .enGarantia false = false := rfl

/-- Art. 133: el endoso posterior al vencimiento produce los efectos de uno anterior, pero el
posterior al protesto por falta de pago, o hecho vencido el plazo para levantarlo, produce "los
efectos de una cesión ordinaria." -/
def efectoDelEndosoTardio (despuesDelProtesto vencidoElPlazoDeProtesto : Bool) :
    EfectoDeTransmision :=
  if despuesDelProtesto || vencidoElPlazoDeProtesto then .cesionOrdinaria else .endoso

example : efectoDelEndosoTardio false false = .endoso := rfl
example : efectoDelEndosoTardio true false = .cesionOrdinaria := rfl

end LeyesEcuador.CodigoComercio
