import LeyesEcuador.Basico

/-!
# Contratos, garantías y privilegios sobre aeronaves (Código de Comercio, Arts. 1255 a 1297)

Autor: Daniel Sánchez

Los montos están en centavos y los plazos en años o meses.
-/

namespace LeyesEcuador.CodigoComercio.Aeronaves

/-! ## Arts. 1255 a 1270: arrendamiento, fletamento e intercambio -/

inductive Arriendo where
  | financiero
  | operativo
  deriving Repr, DecidableEq

/-- Art. 1255: el financiero "incluye una opción a compra al terminar el plazo contractual"; el
operativo no la incluye "y no implica nacionalización de las aeronaves". -/
def incluyeOpcionDeCompra : Arriendo → Bool
  | .financiero => true
  | .operativo => false

inductive Modalidad where
  | dryLease
  | wetLease
  deriving Repr, DecidableEq

inductive Parte where
  | arrendador
  | arrendatario
  deriving Repr, DecidableEq

/-- Art. 1256: en el dry lease el control operacional "está a cargo del arrendamiento"; en el wet
lease "el control operacional permanece en el arrendador". Se lee arrendatario en la primera
(I-4514). -/
def controlOperacional : Modalidad → Parte
  | .dryLease => .arrendatario
  | .wetLease => .arrendador

/-- Art. 1261: el arrendamiento "produce la transferencia de la condición de explotador del
arrendador al arrendatario". En el wet lease se choca con el Art. 1256 (I-4515); se sigue el
control operacional. -/
def explotador (m : Modalidad) : Parte := controlOperacional m

/-- Art. 1260: no se cede ni subarrienda "sin el consentimiento expreso del arrendador", y "En
ningún caso se admitirá la cesión o subarriendo parcial de la aeronave." -/
def puedeSubarrendar (consentimientoExpreso parcial : Bool) : Bool :=
  consentimientoExpreso && !parcial

theorem parcial_nunca (c : Bool) : puedeSubarrendar c true = false := by simp [puedeSubarrendar]

/-- Art. 1265: el fletamento "deberá constar por escrito". Art. 1269: los contratos de intercambio
"constarán por escrito". Art. 1270: si se conviene como arrendamiento, "será inscrito en el registro
aeronáutico nacional".
Art. 1265: "El contrato de fletamento deberá constar por escrito." Art. 1269: "En todo caso los
contratos de intercambio constarán por escrito." -/
def intercambioEnRegla (escrito comoArrendamiento inscrito : Bool) : Bool :=
  escrito && (!comoArrendamiento || inscrito)

/-- Art. 1266: excedida la duración sin culpa del fletante, el fletador paga "un precio
proporcional, adicional al que fuere establecido". -/
def precioAdicional (precio : Centavos) (duracionPactada duracionReal : Nat)
    (culpaDelFletante : Bool) : Centavos :=
  if culpaDelFletante then 0 else precio * (duracionReal - duracionPactada) / duracionPactada

/-- Un fletamento de US$ 90.000 por 30 días que dura 40 sin culpa del fletante. -/
example : precioAdicional (usd 90000) 30 40 false = usd 30000 ∧
    precioAdicional (usd 90000) 30 25 false = 0 := by decide

/-- Art. 1267: "El fletante responderá solidariamente con el fletador para con el usuario que
utilice efectivamente la aeronave". -/
def puedeDemandarElUsuario (esFletante esFletador : Bool) : Bool := esFletante || esFletador

/-! ## Arts. 1274 a 1280: la prenda aeronáutica -/

inductive Bien where
  | aeronave
  | motor
  | helice
  | parteORepuesto
  | otro
  deriving Repr, DecidableEq

/-- Art. 1274: la prenda recae "sobre las aeronaves, sus motores, hélices, partes y repuestos". -/
def admitePrenda : Bien → Bool
  | .otro => false
  | _ => true

/-- Art. 1275: el contrato se inscribe, y "Mientras subsista dicha inscripción, al contrato no
afectará ninguna transferencia o derecho que se constituya sobre el bien dado en prenda
aeronáutica", salvo consentimiento expreso del acreedor. -/
def afectaALaPrenda (inscrita consienteElAcreedor : Bool) : Bool := !inscrita || consienteElAcreedor

/-- Art. 1278: la prenda asegura "el importe del préstamo, sus intereses y gastos". -/
def montoAsegurado (prestamo intereses gastos : Centavos) : Centavos :=
  prestamo + intereses + gastos

/-- Art. 1279: los derechos del acreedor prendario "se extienden al importe de las indemnizaciones"
de los seguros de los bienes. Art. 1285: el hipotecario, si la aeronave se destruye o es requisada,
"sobre el monto del seguro y sobre la indemnización". Lo que recibe el acreedor no pasa de su
crédito. -/
def alAcreedor (credito indemnizacion : Centavos) : Centavos := min credito indemnizacion

/-- Art. 1280: el juez ordena el remate, "siendo necesario únicamente el avalúo de esta, si éste no
se hubiere consignado en el contrato". -/
def requiereAvaluo (avaluoEnElContrato : Bool) : Bool := !avaluoEnElContrato

/-! ## Arts. 1282 a 1287: la hipoteca -/

/-- Art. 1282: el instrumento "deberá constar con precisión" partes, matrícula, seguros y crédito;
en una hipoteca abierta no se requiere el importe; en una aeronave en construcción, en lugar de
matrícula y seguros, "la trascripción del contrato de construcción y se indicará la etapa"
(I-4516). -/
structure Instrumento where
  partes : Bool
  matricula : Bool
  seguros : Bool
  importe : Bool
  interesesPlazoYLugar : Bool
  contratoDeConstruccionYEtapa : Bool
  deriving Repr, DecidableEq

def instrumentoCompleto (abierta enConstruccion : Bool) (i : Instrumento) : Bool :=
  i.partes && (abierta || i.importe) && i.interesesPlazoYLugar &&
    (if enConstruccion then i.contratoDeConstruccionYEtapa else i.matricula && i.seguros)

/-- Art. 1283: "Salvo estipulación en contrario, la hipoteca aeronáutica se extiende a la
indemnización del seguro por pérdida o avería" y a las debidas por daños de terceros. -/
def seExtiendeAIndemnizaciones (pactoEnContrario : Bool) : Bool := !pactoEnContrario

/-- Art. 1284: las aeronaves hipotecadas no salen con fines de exportación "sin el expreso
consentimiento dado por escrito del acreedor hipotecario". -/
def puedeExportarse (hipotecada consentimientoEscrito : Bool) : Bool :=
  !hipotecada || consentimientoEscrito

/-- Art. 1287: la hipoteca se extingue por pérdida o destrucción total, renuncia, extinción de la
obligación, adjudicación en remate, y "Por haber transcurrido diez años contados a partir de la
fecha de su inscripción, si ésta no fuere renovada". La renovación abre
otros diez años (I-4626). -/
def extinguida (destruida renuncia obligacionExtinta adjudicada : Bool)
    (anosDesdeLaInscripcionORenovacion : Nat) : Bool :=
  destruida || renuncia || obligacionExtinta || adjudicada ||
    decide (10 ≤ anosDesdeLaInscripcionORenovacion)

theorem sin_causal_antes_de_diez_anos (a : Nat) (h : a < 10) :
    extinguida false false false false a = false := by
  have : ¬ 10 ≤ a := by omega
  simp [extinguida, this]

/-! ## Arts. 1290 a 1297: embargo preventivo y privilegios -/

inductive CausaDeEmbargo where
  | creditoImpagoParaElViaje
  | creditoDelVendedorPorIncumplimiento
  | derechoRealSobreLaAeronave
  | otra
  deriving Repr, DecidableEq

/-- Art. 1290: el embargo preventivo "podrá decretarse, por juez competente, solamente en los
siguientes casos". -/
def procedeEmbargoPreventivo : CausaDeEmbargo → Bool
  | .otra => false
  | _ => true

/-- Art. 1294: el título rige aunque la aeronave no la explote su propietario, salvo que este o el
poseedor haya sido desposeído "por un acto ilícito o medie mala fe del acreedor". -/
def seAplicanLosPrivilegios (laExplotaElPropietario desposeidoPorIlicito malaFeDelAcreedor : Bool) :
    Bool :=
  laExplotaElPropietario || (!desposeidoPorIlicito && !malaFeDelAcreedor)

inductive Privilegio where
  | judicialesYConservacion
  | asistenciaOSalvamento
  | impuestosAeroportuarios
  | gastosDelComandante
  | salarios
  | hipoteca
  deriving Repr, DecidableEq

/-- Art. 1295: tienen privilegio las tasas y expensas judiciales, la asistencia, los impuestos
aeroportuarios, los gastos del comandante y los salarios. El orden es el de las letras (I-4517).
Art. 1286: la hipoteca va "inmediatamente después de los créditos privilegiados".
Art. 1295: "Gozarán de privilegio, para los efectos de este título, sobre la aeronave los
créditos causados por". -/
def rango : Privilegio → Nat
  | .judicialesYConservacion => 0
  | .asistenciaOSalvamento => 1
  | .impuestosAeroportuarios => 2
  | .gastosDelComandante => 3
  | .salarios => 4
  | .hipoteca => 5

theorem la_hipoteca_va_al_final (p : Privilegio) : rango p ≤ rango .hipoteca := by
  cases p <;> decide

/-- Art. 1295, letras d) y e): los gastos del comandante y los salarios tienen privilegio solo por
el último viaje, que es el 0. La letra b) pide además que la asistencia sea "durante la vigencia de
la hipoteca aeronáutica", lo que aquí se supone. -/
def gozaDePrivilegio (viaje : Nat) : Privilegio → Bool
  | .gastosDelComandante | .salarios => viaje == 0
  | .hipoteca => false
  | _ => true

/-- Art. 1296: "los créditos privilegiados causados en el último viaje gozarán de preferencia a los
provenientes de los viajes precedentes". El viaje 0 es el último. Art. 1286: la hipoteca va
después de todo crédito privilegiado, de cualquier viaje, y antes de los que no lo son. Entre dos
hipotecas decide la inscripción (Art. 1282). -/
def pagaAntes (viajeA : Nat) (a : Privilegio) (viajeB : Nat) (b : Privilegio) : Bool :=
  match a, b with
  | .hipoteca, .hipoteca => false
  | .hipoteca, q => !gozaDePrivilegio viajeB q
  | p, .hipoteca => gozaDePrivilegio viajeA p
  | p, q => gozaDePrivilegio viajeA p && (!gozaDePrivilegio viajeB q ||
      decide (viajeA < viajeB) || (viajeA == viajeB && decide (rango p < rango q)))

theorem la_hipoteca_no_antecede (v w : Nat) (p : Privilegio) (h : gozaDePrivilegio w p = true) :
    pagaAntes v .hipoteca w p = false := by
  cases p <;> simp_all [pagaAntes, gozaDePrivilegio]

/-- Art. 1296: los de igual categoría "se cobrarán a prorrata". -/
def prorrata (disponible : Centavos) (creditos : List Centavos) : List Centavos :=
  if creditos.sum ≤ disponible then creditos else repartir disponible creditos

theorem prorrata_no_excede (d : Centavos) (c : List Centavos) : (prorrata d c).sum ≤ d := by
  unfold prorrata
  split
  · assumption
  · exact repartir_sum_le d c

/-- Art. 1297: los privilegios se ejercen sobre la aeronave; "La carga y el flete serán afectados
por los créditos, sólo en el caso de que los gastos causados por el salvamento de la aeronave los
hayan beneficiado especialmente." -/
def bienesAfectados (salvamentoLosBeneficio : Bool) : List String :=
  ["aeronave", "accesorios"] ++ (if salvamentoLosBeneficio then ["carga", "flete"] else [])

end LeyesEcuador.CodigoComercio.Aeronaves
