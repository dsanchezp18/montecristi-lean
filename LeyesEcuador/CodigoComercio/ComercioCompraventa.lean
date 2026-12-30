import LeyesEcuador.Basico

/-!
# La compraventa mercantil (Código de Comercio, Arts. 296 a 339)

Autor: Daniel Sánchez

Los plazos de días corren en calendario y los de horas, en horas corridas (I-4101).
-/

namespace LeyesEcuador.CodigoComercio.Compraventa

/-! ## Arts. 296 a 303: el contrato -/

inductive Figura where
  | venta
  | permuta
  deriving Repr, DecidableEq

/-- Art. 296: con precio en dinero y cosa, "se entenderá permuta si la cosa vale más que el
dinero, y venta en el caso contrario." -/
def figura (dinero valorDeLaCosa : Nat) : Figura :=
  if dinero < valorDeLaCosa then .permuta else .venta

example : figura 50 50 = .venta ∧ figura 49 50 = .permuta := by decide

/-- Art. 297: las disposiciones del título no se aplican a las compraventas civiles, "ni a las
compraventas judiciales dentro de procesos de remate" ni a las reguladas por otras leyes. -/
def seAplica (mercantil judicialDeRemate reguladaPorOtraLey : Bool) : Bool :=
  mercantil && !judicialDeRemate && !reguladaPorOtraLey

/-- Art. 299: a falta de prueba en contrario, el lugar del perfeccionamiento es "el
establecimiento o el lugar de residencia del comprador." -/
def lugarDelContrato (fijado : Option Nat) (delComprador : Nat) : Nat := fijado.getD delComprador

/-- Art. 300: "El contrato de compraventa mercantil constará por escrito, excepto en los casos en
que las partes desean formularlo de manera verbal". Art. 300: no vale si otras leyes obligan a
celebrarlo por escrito. -/
def formaValida (escrito otraLeyExigeEscrito : Bool) : Bool := escrito || !otraLeyExigeEscrito

/-- Art. 301: si el contrato escrito exige que toda modificación se haga igual, "no podrá
modificarse de otra forma." -/
def modificacionValida (clausulaDeForma porEscrito : Bool) : Bool := !clausulaDeForma || porEscrito

/-- Art. 302: la terminación unilateral surte efecto "a partir de que hayan transcurrido 72 horas
desde la recepción de la notificación"; en ese plazo el incumplido puede cumplir, y "surtirá
efecto sólo si se notifica por escrito a la otra parte." -/
def terminacionSurte (porEscrito : Bool) (horas : Nat) (cumplioEnElPlazo : Bool) : Bool :=
  porEscrito && decide (72 ≤ horas) && !cumplioEnElPlazo

example : terminacionSurte true 71 false = false ∧ terminacionSurte true 72 false = true ∧
    terminacionSurte true 100 true = false := by decide

/-- Art. 303: en la resolución, "el juez o el árbitro no podrán conceder al vendedor ningún plazo
de gracia." -/
def plazoDeGraciaAlVendedor : Nat := 0

/-! ## Arts. 305 a 319: la entrega y la conformidad -/

inductive LugarDeEntrega where
  | pactado
  | primerPorteador
  | dondeSeExtraigaOProduzca
  | establecimientoDelVendedor
  deriving Repr, DecidableEq

/-- Art. 305: si no hay lugar determinado, se entrega al primer porteador cuando hay transporte,
en el lugar de la masa o producción en mercaderías no identificadas, y en los demás casos donde
"el vendedor tenga su establecimiento en el momento de la celebración del contrato." -/
def lugarDeEntrega (hayLugarPactado conTransporte aExtraerOProducir : Bool) : LugarDeEntrega :=
  if hayLugarPactado then .pactado
  else if conTransporte then .primerPorteador
  else if aExtraerOProducir then .dondeSeExtraigaOProduzca
  else .establecimientoDelVendedor

/-- Art. 306: si las mercaderías entregadas al porteador no están identificadas ni pueden serlo
por los documentos, "el vendedor deberá enviar al comprador un aviso de expedición". -/
def debeAvisarExpedicion (identificadas identificablesPorDocumentos : Bool) : Bool :=
  !identificadas && !identificablesPorDocumentos

/-- Art. 309: con fecha, "en esa fecha"; con plazo, "en cualquier momento dentro de ese plazo,
a menos que resulte que corresponde al comprador elegir la fecha";
"En cualquier otro caso, se entenderá que la obligación de entrega es inmediata." -/
inductive PactoDeEntrega where
  | fecha (dia : Nat)
  | plazo (desde hasta : Nat) (elegidaPorElComprador : Option Nat)
  | ninguno
  deriving Repr, DecidableEq

def entregaATiempo (celebracion : Nat) : PactoDeEntrega → Nat → Bool
  | .fecha d, dia => dia == d
  | .plazo a b e, dia => decide (a ≤ dia ∧ dia ≤ b) && e.all (· == dia)
  | .ninguno, dia => dia == celebracion

/-- Art. 310: si entregó documentos antes, el vendedor puede "hasta el momento fijado para la
entrega, subsanar cualquier falta de conformidad de los documentos" si no causa inconvenientes ni
gastos excesivos. -/
def puedeSubsanarDocumentos (hoy fijado : Nat) (causaInconvenientes : Bool) : Bool :=
  decide (hoy ≤ fijado) && !causaInconvenientes

/-- Art. 312: "El vendedor deberá entregar mercaderías cuya cantidad, calidad y tipo correspondan a
los estipulados en el contrato". Art. 313: "Salvo que las partes hayan pactado otra cosa", ser apta
para el uso ordinario y el especial hecho saber, tener las cualidades de la muestra y estar envasada
"en la forma habitual para tales mercaderías". -/
structure Mercaderia where
  cantidadCalidadYTipo : Bool
  envasePactado : Bool
  usoOrdinario : Bool
  usoEspecialAvisado : Bool
  comoLaMuestra : Bool
  envaseAdecuado : Bool
  /-- Las partes se apartaron de los literales del Art. 313. -/
  pactoDistinto : Bool
  deriving Repr, DecidableEq

def conforme (m : Mercaderia) : Bool :=
  m.cantidadCalidadYTipo && m.envasePactado &&
    (m.pactoDistinto ||
      (m.usoOrdinario && m.usoEspecialAvisado && m.comoLaMuestra && m.envaseAdecuado))

/-- Art. 314: el vendedor no responde de la falta de conformidad "que el comprador conociera o no
hubiera podido ignorar en el momento de la celebración del contrato." Art. 315: responde de la
que "exista en el momento de la transmisión del riesgo al comprador", y de la posterior
imputable a su incumplimiento. -/
def respondeElVendedor (conocidaAlContratar existiaAlTransmitir imputableAlVendedor : Bool) :
    Bool :=
  !conocidaAlContratar && (existiaAlTransmitir || imputableAlVendedor)

/-- Art. 316: el comprador "deberá examinar o hacer examinar las mercaderías en el plazo máximo de
siete días de entregadas". Con transporte, el examen "podrá aplazarse hasta que éstas hayan
llegado a su destino." -/
def finDelExamen (entrega : Nat) (llegada : Option Nat) : Nat := llegada.getD entrega + 7

/-- Art. 317: el comprador pierde el derecho si no comunica la inconformidad "dentro del plazo
señalado en el artículo anterior, a partir del momento en que la haya o debiera haberla
descubierto." Son siete días desde el descubrimiento (I-4107). -/
def conservaElReclamo (descubierta comunicada : Nat) : Bool := decide (comunicada ≤ descubierta + 7)

example : finDelExamen 0 (some 30) = 37 ∧ conservaElReclamo 10 17 = true ∧
    conservaElReclamo 10 18 = false := by decide

/-- Art. 318: "El comprador no está obligado a aceptar las mercaderías que no fueren conformes al
contrato." Art. 319: deben entregarse libres de gravamen "a menos que el comprador convenga en
aceptarlas". -/
def debeAceptar (esConforme libre aceptaLasCargas : Bool) : Bool :=
  esConforme && (libre || aceptaLasCargas)

/-! ## Arts. 321 a 326: derechos del comprador -/

/-- Art. 321: puede exigir el cumplimiento "a menos que haya ejercido un derecho o acción
incompatible con esa exigencia." -/
def puedeExigirCumplimiento (ejercioIncompatible : Bool) : Bool := !ejercioIncompatible

/-- Art. 324: el plazo adicional que pide el vendedor "no podrá ser mayor al originalmente
establecido"; si el comprador no responde "dentro del plazo de 72 horas, su petición se entenderá
rechazada." El plazo "podrá ampliarse por acuerdo entre las partes." -/
def plazoAdicionalConcedido (pedido original ampliacion horasHastaRespuesta : Nat)
    (acepta : Bool) : Bool :=
  acepta && decide (horasHastaRespuesta ≤ 72 + ampliacion) && decide (pedido ≤ original)

theorem sin_respuesta_se_rechaza (p o a h : Nat) :
    plazoAdicionalConcedido p o a h false = false := rfl

/-- Art. 325: entregadas las mercaderías, el comprador pierde el derecho a terminar si no lo hace,
en la entrega tardía, "dentro del plazo previsto en el artículo anterior", que son las 72 horas
(I-4108); en otro incumplimiento, "dentro de un plazo máximo de siete días, de haber conocido el
incumplimiento." -/
def puedeTerminarElComprador (entregaTardia : Bool) (horasDesdeQueSupo : Nat) : Bool :=
  decide (horasDesdeQueSupo ≤ if entregaTardia then 72 else 7 * 24)

example : puedeTerminarElComprador true 73 = false ∧
    puedeTerminarElComprador false 168 = true := by decide

/-- Art. 326: de una cantidad mayor el comprador puede rehusar el excedente; si lo recibe,
"deberá pagarla al precio del contrato." -/
def precioARecibir (pactada recibida precioUnitario : Nat) : Nat :=
  precioUnitario * pactada + precioUnitario * (recibida - pactada)

theorem el_excedente_al_precio_del_contrato (p r u : Nat) (h : p ≤ r) :
    precioARecibir p r u = u * r := by
  simp only [precioARecibir, ← Nat.mul_add]
  congr 1
  omega

/-! ## Arts. 330 a 339: obligaciones del comprador -/

inductive LugarDePago where
  | pactado
  | entrega
  | establecimientoDelVendedor
  deriving Repr, DecidableEq

/-- Art. 330: sin otro lugar, se paga "En el establecimiento del vendedor" o, contra entrega, "en
el lugar en que se efectúe la entrega." -/
def lugarDePago (hayLugarPactado contraEntrega : Bool) : LugarDePago :=
  if hayLugarPactado then .pactado
  else if contraEntrega then .entrega
  else .establecimientoDelVendedor

/-- Art. 332: si no debía pagar "en otro momento determinado", paga cuando ponen las mercaderías a
su disposición. "El comprador no estará obligado a pagar el precio mientras no haya tenido la
posibilidad de examinar las mercaderías", salvo estipulación o modalidades incompatibles. -/
def debePagarYa (fechaPactada : Option Nat) (hoy : Nat)
    (puestasADisposicion pudoExaminar pactoOModalidadIncompatible : Bool) : Bool :=
  (match fechaPactada with
    | some f => decide (f ≤ hoy)
    | none => puestasADisposicion) && (pudoExaminar || pactoOModalidadIncompatible)

/-- Art. 337: fijado un plazo suplementario, el vendedor no puede accionar durante él, "a menos que
haya recibido notificación del comprador de que no cumplirá". -/
def vendedorPuedeAccionar (dentroDelSuplementario avisoDeNoCumplir : Bool) : Bool :=
  !dentroDelSuplementario || avisoDeNoCumplir

/-- Art. 338: pagado el precio, el vendedor pierde el derecho a terminar por cumplimiento tardío si
no lo hace antes de saber que se cumplió, y por otro incumplimiento "dentro de un plazo de 72
horas". Art. 338: "Este plazo podrá ser ampliado por las partes." -/
def puedeTerminarElVendedor (pagado tardio yaSabeQueCumplio : Bool) (horas ampliacion : Nat) :
    Bool :=
  !pagado || if tardio then !yaSabeQueCumplio else decide (horas ≤ 72 + ampliacion)

theorem sin_pago_no_se_pierde (t s : Bool) (h a : Nat) :
    puedeTerminarElVendedor false t s h a = true := rfl

/-- Art. 339: si el comprador no usa el plazo para especificar de otro modo, "la especificación
hecha por el vendedor tendrá fuerza vinculante." -/
def especificacion (delVendedor : Nat) (delComprador : Option Nat) : Nat :=
  delComprador.getD delVendedor

end LeyesEcuador.CodigoComercio.Compraventa
