/-!
# El transporte multimodal (Código de Comercio, Arts. 1333 a 1348)

Autor: Daniel Sánchez

Los plazos están en días de calendario.
-/

namespace LeyesEcuador.CodigoComercio.Multimodal

/-- Art. 1333, letra a): es el porte "por lo menos de dos modos diferentes de transporte". Los
modos usados se dan como lista de códigos. -/
def esMultimodal (modos : List Nat) : Bool := modos.any (fun m => modos.any (· != m))

example : esMultimodal [1, 1] = false ∧ esMultimodal [1, 2] = true := by decide

/-! ## Arts. 1336 a 1340: el documento -/

inductive Forma where
  | aLaOrden
  | alPortador
  | noNegociable
  deriving Repr, DecidableEq

/-- Art. 1336, letras b) y c): a la orden "será transferible por endoso"; al portador,
"transferible sin endoso".
Art. 1336: "Se extenderá a la orden o al portador". -/
def requiereEndoso : Forma → Option Bool
  | .aLaOrden => some true
  | .alPortador => some false
  | .noNegociable => none

/-- Art. 1337: en forma no negociable "se mencionará el nombre del consignatario". -/
def formaCompleta (f : Forma) (nombraConsignatario : Bool) : Bool :=
  match f with
  | .noNegociable => nombraConsignatario
  | _ => true

/-- Art. 1338: en el documento "deberán constar" las mercancías, su estado, los intervinientes, los
lugares y fechas, si es negociable, la firma, el flete y el itinerario. Los datos condicionales
cuentan solo si se dan.
Art. 1338: "En el documento de transporte multimodal deberán constar los datos siguientes". -/
structure Documento where
  mercancias : Bool
  estadoAparente : Bool
  operador : Bool
  expedidor : Bool
  consignatarioSiSeComunico : Bool
  lugarYFechaDeCustodia : Bool
  lugarDeEntrega : Bool
  plazoSiSeConvino : Bool
  declaraSiEsNegociable : Bool
  lugarYFechaDeEmision : Bool
  firma : Bool
  fleteSiProcede : Bool
  itinerarioSiSeConoce : Bool
  deriving Repr, DecidableEq

def documentoCompleto (d : Documento) : Bool :=
  d.mercancias && d.estadoAparente && d.operador && d.expedidor && d.consignatarioSiSeComunico &&
    d.lugarYFechaDeCustodia && d.lugarDeEntrega && d.plazoSiSeConvino && d.declaraSiEsNegociable &&
    d.lugarYFechaDeEmision && d.firma && d.fleteSiProcede && d.itinerarioSiSeConoce

/-- Art. 1339: si no se anota el estado aparente, "se considerará que las mercancías se hallaban en
buen estado aparente". `anotado` es si constaban en buen estado. -/
def buenEstadoAparente (anotado : Option Bool) : Bool := anotado.getD true

/-! ## Arts. 1341 a 1348: responsabilidad y prescripción -/

/-- Art. 1341: abarca "desde el momento en que toma las mercancías bajo su custodia hasta el momento
en que las entrega". Art. 1343: responde de lo ocurrido en custodia "a menos que pruebe" que se
adoptaron todas las medidas y protocolos.
Art. 1343: "El operador de transporte multimodal será responsable de los perjuicios resultantes
de la pérdida o el daño de las mercancías". -/
def responde (custodiaDesde entrega hecho : Nat) (probadasLasMedidas : Bool) : Bool :=
  decide (custodiaDesde ≤ hecho ∧ hecho ≤ entrega) && !probadasLasMedidas

/-- Art. 1344: hay retraso si no se entrega en el plazo acordado o, sin acuerdo, en el "sería
razonable exigir de un operador de transporte multimodal diligente". -/
def hayRetraso (plazoAcordado : Option Nat) (plazoRazonable diasTranscurridos : Nat) : Bool :=
  decide (plazoAcordado.getD plazoRazonable < diasTranscurridos)

/-- Art. 1344: sin entrega "dentro de los noventa días calendario siguientes a la fecha de entrega"
se pueden considerar perdidas, "a falta de prueba en contrario". -/
def puedenDarsePorPerdidas (entregadas pruebaEnContrario : Bool) (diasTrasLaFecha : Nat) : Bool :=
  !entregadas && !pruebaEnContrario && decide (90 < diasTrasLaFecha)

/-- Art. 1345: no hay limitación si el daño vino de acto u omisión "con intención de causar tal
pérdida, daño o retraso o temerariamente y a sabiendas". Vale para el operador y para sus
empleados. -/
def puedeLimitar (intencion temeridadASabiendas : Bool) : Bool :=
  !intencion && !temeridadASabiendas

/-- Art. 1348: sin procedimiento iniciado en ese plazo, la acción "prescribirá en el plazo de un año
contado a partir del día siguiente" a la entrega, o a la fecha en que debió entregarse. El año son
365 días (I-02). -/
def prescrita (inicioDelProcedimiento entrega : Option Nat) (debioEntregarse hoy : Nat) : Bool :=
  decide (entrega.getD debioEntregarse + 365 < inicioDelProcedimiento.getD hoy)

theorem iniciado_a_tiempo_no_prescribe (e : Option Nat) (d i h : Nat) (hi : i ≤ e.getD d + 365) :
    prescrita (some i) e d h = false := by
  simpa [prescrita] using hi

end LeyesEcuador.CodigoComercio.Multimodal
