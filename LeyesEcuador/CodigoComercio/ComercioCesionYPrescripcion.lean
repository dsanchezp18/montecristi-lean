import LeyesEcuador.Basico

/-!
# Cesión de derechos, contratos y deudas, nulidad y prescripción (Código de Comercio, Arts. 272 a 294)

Autor: Daniel Sánchez
-/

namespace LeyesEcuador.CodigoComercio.Cesion

/-- Art. 272: la cesión "no tendrá efecto entre el cedente y el cesionario sino en virtud de la
entrega del título" o de la documentación del derecho. -/
def surteEfectoEntreLasPartes (entregaTitulo documentacion esTituloValor : Bool) : Bool :=
  if esTituloValor then entregaTitulo else entregaTitulo || documentacion

/-- Art. 273: no surte efecto contra el deudor ni terceros "mientras no ha sido notificada por el
cesionario al deudor, o aceptada por éste." -/
def oponibleAlDeudor (notificada aceptada : Bool) : Bool := notificada || aceptada

/-- Art. 274: "Los créditos mercantiles, tanto los existentes como los futuros, se entenderán
transferidos, salvo pacto en contrario, en el momento de celebrarse el acuerdo de cesión." -/
def momentoDeTransferencia (acuerdo : Nat) (pactado : Option Nat) : Nat := pactado.getD acuerdo

/-- Art. 274: la cesión recae sobre créditos existentes o futuros "siempre que sean
identificables." -/
def cesible (identificable : Bool) : Bool := identificable

/-- Excepción que se quiere oponer. -/
inductive Excepcion where
  | delCredito
  | personal (reservada : Bool)
  deriving Repr, DecidableEq

/-- Art. 275: el deudor opone al cesionario "las excepciones que atañen a la naturaleza y validez
del crédito" que tenía contra el acreedor original, "pero no las que nacen de la relación personal
con aquel acreedor." -/
def oponibleAlCesionarioDelCredito : Excepcion → Bool
  | .delCredito => true
  | .personal _ => false

/-- Art. 281: el cesionario del contrato opone las excepciones reales y no las de otras relaciones
con el cedente, "salvo que hubiere hecho expresa reserva de ellas en el momento en que consintió
en la sustitución." -/
def oponiblePorElCesionarioDelContrato : Excepcion → Bool
  | .delCredito => true
  | .personal reservada => reservada

/-- Art. 275: la compensación con el nuevo acreedor cabe "desde el instante en que se haya
notificado la cesión." -/
def puedeCompensarConElNuevo (notificacion : Option Nat) (hoy : Nat) : Bool :=
  notificacion.any (fun n => decide (n ≤ hoy))

/-- Art. 277: "La cesión de contrato siempre requerirá el consentimiento de la contraparte
contractual o del resto de los contratantes." -/
def cesionDeContratoValida (consienten : List Bool) : Bool :=
  !consienten.isEmpty && consienten.all (· == true)

/-- Art. 279: la sustitución cabe "si la ejecución no está concluida y si la contraparte consiente
en ello." Con consentimiento previo, "la sustitución será eficaz desde el momento en que haya sido
notificada o que la otra haya aceptado." -/
def sustitucionEficaz (concluida consintio consentimientoPrevio notificada aceptada : Bool) :
    Bool :=
  !concluida && consintio && (!consentimientoPrevio || notificada || aceptada)

/-- Art. 280: el cedente queda liberado desde que la sustitución es eficaz. Art. 280: "Si el
cesionario declarare que no libera al cedente, y pese a ello se lleva a cabo la cesión, el
cedente queda obligado por el total de la obligación". El texto dice cesionario (I-4106). -/
def deudaDelCedente (noSeLibera : Bool) (total cumplidoPorCesionario : Nat) : Nat :=
  if noSeLibera then total - cumplidoPorCesionario else 0

theorem liberado_no_debe (t c : Nat) : deudaDelCedente false t c = 0 := rfl

/-! ## Arts. 284 a 287: cesión de deuda -/

/-- Art. 284: la transferencia por acuerdo entre deudores "requiere siempre el consentimiento
expreso del acreedor"; si se ejecuta sin él, "tanto el deudor originario como el nuevo deudor
quedarán solidariamente obligados". Art. 285: "Salvo pacto en contrario con el acreedor, el
deudor originario y el nuevo deudor responden solidariamente." La liberación es del Art. 285:
"El acreedor puede liberar al deudor originario." -/
def responden (consiente libera : Bool) : Nat :=
  if consiente && libera then 1 else 2

theorem sin_consentimiento_responden_los_dos (l : Bool) : responden false l = 2 := by
  simp [responden]

/-- Art. 286: con consentimiento anticipado, la transferencia surte efectos cuando se notifica
al acreedor "o cuando el acreedor la reconoce." Debe constar "por escrito en el mismo contrato o
en documento separado que haga referencia expresa al contrato". -/
def surteEfectoLaDeuda (porEscrito notificada reconocida : Bool) : Bool :=
  porEscrito && (notificada || reconocida)

/-- Art. 287: el nuevo deudor opone las excepciones reales del originario; "No podrá oponer las
excepciones personales del deudor originario." -/
def oponiblePorElNuevoDeudor : Excepcion → Bool
  | .delCredito => true
  | .personal _ => false

/-! ## Arts. 290 a 294: ineficacia y prescripción -/

/-- Art. 290: es inoponible a terceros el acto celebrado "sin cumplir con los requisitos de
publicidad que la ley exija." -/
def oponibleATerceros (exigePublicidad cumplida : Bool) : Bool := !exigePublicidad || cumplida

/-- Art. 291: la nulidad de una cláusula "no acarrea necesariamente la nulidad de todo el
negocio", salvo cuando "las partes no lo habrían celebrado sin la estipulación o parte viciada de
nulidad." -/
def nuloTodoElNegocio (clausulaNula sinEllaNoSeCelebraba : Bool) : Bool :=
  clausulaNula && sinEllaNoSeCelebraba

/-- Art. 292: la prescripción se computa desde que la acción pudo hacerse valer; en obligaciones a
plazo, "a partir del día siguiente a su vencimiento." -/
def inicioDeLaPrescripcion (exigible : Nat) (vencimiento : Option Nat) : Nat :=
  match vencimiento with
  | some v => v + 1
  | none => exigible

/-- Art. 293: "En ningún caso el juez declarará de oficio la prescripción." -/
def juezDeclaraPrescripcion (transcurrida alegada : Bool) : Bool := transcurrida && alegada

theorem de_oficio_nunca (t : Bool) : juezDeclaraPrescripcion t false = false := by
  simp [juezDeclaraPrescripcion]

/-- Art. 294: "El que cumpliere una obligación prescrita, no tendrá derecho a la repetición de lo
pagado." -/
def repeticion (prescrita : Bool) (pagado : Nat) (debido : Bool) : Nat :=
  if prescrita || debido then 0 else pagado

end LeyesEcuador.CodigoComercio.Cesion
