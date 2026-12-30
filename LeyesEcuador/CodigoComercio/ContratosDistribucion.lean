import LeyesEcuador.Basico

/-!
# La distribución o concesión mercantil (Código de Comercio, Arts. 528 a 557)

Autor: Daniel Sánchez

Los montos están en centavos; los avisos y plazos de cura, en días; la duración, en años.

Lean prueba, entre otras cosas, que la indemnización por clientela pactada nunca pasa del promedio
anual de utilidades multiplicado por la duración, y que el preaviso es de noventa días.
-/

namespace LeyesEcuador.CodigoComercio

namespace Distribucion

/-! ## Arts. 528 y 530 a 531: ámbito y forma -/

/-- Art. 528: "Quedan excluidos del ámbito de aplicación de este Código los contratos de agencia y
las modalidades de distribución que comporten vinculación de naturaleza laboral". Se lee que la
vinculación laboral excluye, sin borrar la agencia de los Arts. 481 a 499 (I-4217). -/
def excluido (vinculacionLaboral : Bool) : Bool := vinculacionLaboral

/-- Art. 530: requisitos de los literales a) a f). -/
structure Clausulas where
  partes : Bool
  contenidoDelNegocio : Bool
  duracion : Bool
  remuneracion : Bool
  extincion : Bool
  lugarDeEjecucion : Bool
  deriving Repr, DecidableEq

/-- Art. 530: "Los contratos de distribución se celebrarán por escrito". -/
def completo (porEscrito : Bool) (c : Clausulas) : Bool :=
  porEscrito && c.partes && c.contenidoDelNegocio && c.duracion && c.remuneracion &&
    c.extincion && c.lugarDeEjecucion

/-- Art. 530: "En caso de que falte alguno de estos requisitos, con excepción de los establecidos
en los literales a) y b), se presumirá la existencia de un contrato de distribución" (I-4218). -/
def presumeContrato (c : Clausulas) : Bool := c.partes && c.contenidoDelNegocio

theorem completo_presume (e : Bool) (c : Clausulas) (h : completo e c = true) :
    presumeContrato c = true := by
  simp only [completo, Bool.and_eq_true] at h
  simp [presumeContrato, h.1.1.1.1.1.2, h.1.1.1.1.2]

/-- Art. 530: si no se formalizó "por causa imputable a una de las partes, corresponderá a ésta la
carga de probar la existencia de las condiciones contractuales que se separen" del Código. -/
def cargaDeLaPruebaDeCondicionesDistintas (formalizado : Bool) (culpable : Option Bool) :
    Option Bool :=
  if formalizado then none else culpable

/-- Art. 531, literal b: "Salvo pacto en contrario, los derechos de propiedad intelectual se
entenderán de propiedad exclusiva del principal". -/
def propiedadIntelectualDelPrincipal (pactoEnContrario : Bool) : Bool := !pactoEnContrario

/-! ## Arts. 536 a 546: suministro, venta, remuneración y cesión -/

/-- Art. 536: "El proveedor no podrá obligar a la compra de lotes o series de suministro con
productos no requeridos por el distribuidor, o a volúmenes de compra que desborden la demanda
real del distribuidor o las posibilidades de oferta de éste". -/
def compraExigible (productoRequerido : Bool) (volumen demandaReal posibilidadesDeOferta : Nat) :
    Bool :=
  productoRequerido && decide (volumen ≤ demandaReal) && decide (volumen ≤ posibilidadesDeOferta)

/-- Art. 538: "El proveedor se encontrará facultado para ejercer su derecho a la venta directa,
salvo pacto en contrario." -/
def ventaDirectaPermitida (pactoEnContrario : Bool) : Bool := !pactoEnContrario

/-- Art. 538: "El proveedor no podrá prohibir al distribuidor el acceso a la venta por internet,
salvo por motivos de salud pública, seguridad de los consumidores o prohibición de orden
legal." -/
def puedeProhibirInternet (saludPublica seguridad ordenLegal : Bool) : Bool :=
  saludPublica || seguridad || ordenLegal

/-- Art. 541: la remuneración consta "detallada y claramente en el contrato"; puede fijarse por
comunicaciones posteriores "siempre y cuando, conste expresamente en el contrato". -/
def remuneracionValida (detalladaEnContrato porComunicaciones previstasEnContrato : Bool) : Bool :=
  detalladaEnContrato || (porComunicaciones && previstasEnContrato)

/-- Art. 542: sin remuneración determinada el contrato termina, pero por las ventas concretadas
el proveedor concede "una comisión que se considere en un porcentaje aceptable en el mercado". -/
def alFaltarLaRemuneracion (ventasConcretadas porcentajeDeMercado : Nat) : Centavos :=
  porcentaje porcentajeDeMercado ventasConcretadas

/-- Art. 543: los descuentos se fijan "de manera previa a su aplicación" y "se harán constar en
factura siempre y cuando se respeten las disposiciones" sobre control del poder de mercado. -/
def descuentoValido (previo enFactura respetaPoderDeMercado : Bool) : Bool :=
  previo && enFactura && respetaPoderDeMercado

/-- Art. 544: "La cesión total o parcial del contrato de distribución requerirá el consentimiento
del proveedor y del distribuidor." Art. 545: "La cesión podrá ser prohibida por el
proveedor". -/
def cesionValida (consienteProveedor consienteDistribuidor prohibida : Bool) : Bool :=
  consienteProveedor && consienteDistribuidor && !prohibida

/-- Art. 545: es incumplimiento "cualquier mecanismo jurídico por el cual la persona del
distribuidor se vea modificada". -/
def hayIncumplimientoPorCambio (cambiaLaPersona : Bool) : Bool := cambiaLaPersona

/-- Art. 546: "El distribuidor, salvo disposición contractual en contrario, no podrá
sub-contratar la distribución con un tercero." -/
def puedeSubcontratar (elContratoLoPermite : Bool) : Bool := elContratoLoPermite

/-! ## Arts. 547 a 550: duración y terminación -/

/-- Art. 547: sin plazo, cualquiera avisa "con una anticipación de noventa días, que se contarán
desde el día siguiente a la fecha de notificación y hasta el último día del plazo" (I-4219). -/
def diaDeTerminacion (diaDeNotificacion : Nat) : Nat := diaDeNotificacion + 90

def preavisoCumplido (diaDeNotificacion diaDeTermino : Nat) : Bool :=
  decide (diaDeTerminacion diaDeNotificacion ≤ diaDeTermino)

example : preavisoCumplido 10 99 = false ∧ preavisoCumplido 10 100 = true := by decide

/-- Art. 548: los actos del período de preaviso "deberán ser previamente consultados al
proveedor, salvo pacto en contrario". -/
def requiereConsulta (diaDeNotificacion dia : Nat) (pactoEnContrario : Bool) : Bool :=
  !pactoEnContrario && decide (diaDeNotificacion < dia ∧ dia ≤ diaDeTerminacion diaDeNotificacion)

inductive Duracion where
  | fija
  | indefinida
  deriving Repr, DecidableEq

/-- Art. 547: sin duración fijada es indefinido. Art. 549: el de tiempo fijo que sigue
ejecutándose pasado el plazo "se considerará transformado en un contrato de duración
indefinida". -/
def duracionVigente (seFijoPlazo plazoVencido sigueEjecutandose : Bool) : Duracion :=
  if !seFijoPlazo || (plazoVencido && sigueEjecutandose) then .indefinida else .fija

/-- Art. 550: el plazo para subsanar es el del contrato; "A falta de estipulación, se entenderá
que la parte que incumple tiene quince días para subsanar su incumplimiento." -/
def plazoParaSubsanar (pactado : Option Nat) : Nat := pactado.getD 15

/-- Art. 550: se puede terminar sin preaviso si el incumplimiento es "de manera grave o
reiterada" y no se subsanó en el plazo (I-4220). -/
def puedeResolver (graveOReiterado : Bool) (pactado : Option Nat) (diasTranscurridos : Nat)
    (subsanado : Bool) : Bool :=
  graveOReiterado && !subsanado && decide (plazoParaSubsanar pactado < diasTranscurridos)

example : puedeResolver true none 15 false = false ∧ puedeResolver true none 16 false = true := by
  decide

/-! ## Arts. 551 a 553: indemnizaciones por terminación -/

/-- Art. 551: sin justa causa antes del plazo, la indemnización cubre los daños, "lo que faltare
de amortizar de las inversiones que se hubieren efectuado" y el daño por las relaciones
laborales que deban concluirse. -/
def indemnizacionPlazoFijo (sinJustaCausa : Bool)
    (otrosDanios sinAmortizar laborales : Nat) : Nat :=
  if sinJustaCausa then otrosDanios + sinAmortizar + laborales else 0

/-- Art. 552: en el indefinido sin preaviso y "sin que haya transcurrido un plazo razonable para
hacer posible la amortización" se indemniza la falta de amortización y los contratos en
negociación que se perfeccionen "dentro de los siguientes treinta días" del aviso (I-4221). -/
def contratoEnNegociacionCuenta (diaDelAviso diaDePerfeccionamiento : Nat) : Bool :=
  decide (diaDePerfeccionamiento ≤ diaDelAviso + 30)

structure Inversion where
  instruidaYConocidaPorElPrincipal : Bool
  usoAlternativoReal : Bool
  reventaSinGravePerdida : Bool
  amortizadaODebioEstarlo : Bool
  generica : Bool
  deriving Repr, DecidableEq

/-- Art. 553: es no amortizada la inversión instruida y conocida por el principal que no puede
aprovecharse en otro uso ni revenderse sin "grave pérdida". No cuentan "aquellas ya amortizadas
o que debieran estarlo conforme a las escalas fiscales vigentes" ni las genéricas. -/
def noAmortizada (i : Inversion) : Bool :=
  i.instruidaYConocidaPorElPrincipal && !i.usoAlternativoReal && !i.reventaSinGravePerdida &&
    !i.amortizadaODebioEstarlo && !i.generica

theorem amortizada_no_cuenta (i : Inversion) (h : i.amortizadaODebioEstarlo = true) :
    noAmortizada i = false := by simp [noAmortizada, h]

/-! ## Arts. 554 a 557: la clientela -/

/-- Art. 554: "Salvo pacto en contario, la terminación de los contratos de distribución no obligará
al proveedor a indemnizar al distribuidor por la clientela". Art. 557: tampoco procede si se
terminó por "incumplimiento grave" de la otra parte o si, con consentimiento del principal, se
cedió el contrato; en ese caso "se estará a lo pactado". -/
def procedeIndemnizacionPorClientela (pactada incumplimientoGraveDelDistribuidor
    cedidoConConsentimiento : Bool) : Bool :=
  pactada && !incumplimientoGraveDelDistribuidor && !cedidoConConsentimiento

/-- Utilidad antes de impuestos de un año, sumada la participación del 15 % de los
trabajadores. -/
def utilidadDelAnio (antesDeImpuestos participacion : Nat) : Nat := antesDeImpuestos + participacion

/-- Art. 555: la indemnización "no podrá exceder, en ningún caso, del promedio anual de las
utilidades antes de impuestos del distribuidor más el quince por ciento que corresponde a los
trabajadores". Se promedia "a los últimos cinco años, o, en caso de ser inferior, al tiempo de
duración de la relación comercial, multiplicando la utilidad por el tiempo de duración de ésta"
(I-4223). `utilidades` va de la más reciente a la más antigua, una por año, solo de la línea o
producto y ya sumadas con `utilidadDelAnio`. -/
def tope (utilidades : List Nat) : Nat :=
  (utilidades.take 5).sum * utilidades.length / (utilidades.take 5).length

/-- Diez años con US$ 100 en los últimos cinco y US$ 500 antes: cuentan solo los últimos. -/
example : tope (List.replicate 5 100 ++ List.replicate 5 500) = 1000 := by decide

theorem sin_utilidades_no_hay_indemnizacion : tope [] = 0 := rfl

/-- La indemnización pactada, con el tope. -/
def indemnizacionPorClientela (procede : Bool) (pedida : Nat) (utilidades : List Nat) : Nat :=
  if procede then min pedida (tope utilidades) else 0

theorem clientela_no_pasa_del_tope (p : Bool) (x : Nat) (u : List Nat) :
    indemnizacionPorClientela p x u ≤ tope u := by
  unfold indemnizacionPorClientela
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- Art. 556: se puede pedir junto con la general, y "la acción para reclamar por el rubro
indicado en ese artículo prescribirá al año, a contar desde la terminación del contrato".
Meses completos desde la terminación. -/
def clientelaPrescrita (meses : Nat) : Bool := decide (12 ≤ meses)

end Distribucion

end LeyesEcuador.CodigoComercio
