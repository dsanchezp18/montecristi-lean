import LeyesEcuador.Basico

/-!
# La comisión mercantil (Código de Comercio, Arts. 442 a 479)

Autor: Daniel Sánchez

Los montos están en centavos; los plazos, en días o en meses.

Lean prueba, entre otras cosas, que la imputación de pagos del Art. 476 nunca reparte más de lo
que el deudor entregó.
-/

namespace LeyesEcuador.CodigoComercio

namespace Comision

/-! ## Arts. 442, 443 y 447: el encargo -/

/-- Art. 442: "La aceptación se presume siempre que el comisionista realice alguna gestión en el
desempeño del encargo." -/
def aceptado (aceptaExpresamente haceAlgunaGestion : Bool) : Bool :=
  aceptaExpresamente || haceAlgunaGestion

/-- Art. 442: si no acepta "deberá comunicarlo inmediatamente al comitente. Si no lo hiciere,
responderá de los daños y perjuicios". Art. 447: además queda obligado "A tomar, las medidas
conservativas que la naturaleza del negocio requiera, mientras reciba instrucciones". -/
def respondeAlRehusar (avisoInmediato tomoMedidas : Bool) : Bool := !(avisoInmediato && tomoMedidas)

theorem rehusar_sin_avisar_responde (m : Bool) : respondeAlRehusar false m = true := rfl

/-- Art. 443: contenido necesario del contrato. -/
structure Contrato where
  porEscrito : Bool
  descripcionDelEncargo : Bool
  multiplesGestiones : Bool
  duracion : Bool
  valorYFormaDePago : Bool
  hayBienesOFondos : Bool
  detalleDeBienesOFondos : Bool
  deriving Repr, DecidableEq

/-- Art. 443: "El contrato de comisión deberá ser realizado por escrito y deberá contener
necesariamente la descripción del encargo encomendado al comisionista". La duración se exige si
es para múltiples gestiones; el detalle de bienes y fondos, si los hay. -/
def contratoValido (c : Contrato) : Bool :=
  c.porEscrito && c.descripcionDelEncargo && (!c.multiplesGestiones || c.duracion) &&
    c.valorYFormaDePago && (!c.hayBienesOFondos || c.detalleDeBienesOFondos)

example : contratoValido ⟨true, true, false, false, true, false, false⟩ = true ∧
    contratoValido ⟨true, true, true, false, true, false, false⟩ = false := by decide

/-! ## Arts. 444 a 446: frente a terceros -/

/-- En nombre de quién se hace el negocio. -/
inductive Nombre where
  | comisionista
  | comitente
  deriving Repr, DecidableEq

/-- Art. 444: "El comisionista quedará obligado directa y personalmente con la persona que
contrata, como si el negocio relacionado con el encargo fuera suyo." Art. 445: "El comitente no
tiene acción contra la persona con quien ha tratado el
comisionista, y, recíprocamente, ésta no la tiene contra el comitente." Vale cuando se contrató
en nombre propio; en nombre del comitente rige el Art. 446. -/
def hayAccionEntreComitenteYTercero : Nombre → Bool
  | .comisionista => false
  | .comitente => true

/-- Art. 444: el comitente responde por la calidad y el saneamiento "siempre que los defectos no
sean atribuibles al comisionista". -/
def comitenteSanea (defectoAtribuibleAlComisionista : Bool) : Bool :=
  !defectoAtribuibleAlComisionista

/-- Art. 446: "El mandato mercantil no es gratuito por naturaleza." -/
def seRetribuye (pactoDeGratuidad : Bool) : Bool := !pactoDeGratuidad

/-! ## Arts. 448 a 455: ejecución del encargo -/

/-- Art. 448: si el comisionista no recibe instrucciones "dentro de las cuarenta y ocho horas de
haberlas requerido", puede depositar judicialmente las mercaderías para venderlas con
autorización del juez (I-4203). -/
def puedeDepositar (horasDesdeElRequerimiento : Nat) (recibioInstrucciones : Bool) : Bool :=
  !recibioInstrucciones && decide (48 ≤ horasDesdeElRequerimiento)

/-- Art. 448: "La venta de las mercancías se efectuará hasta cubrir el monto que hubiere erogado
el comisionista por causa de la consignación." Lo que se vende para él. -/
def ventaParaReembolso (productoDisponible erogado : Centavos) : Centavos :=
  min productoDisponible erogado

theorem venta_no_pasa_de_lo_erogado (p e : Centavos) : ventaParaReembolso p e ≤ e :=
  Nat.min_le_right _ _

/-- Art. 449: si no ejecuta la comisión o la ejecuta deficientemente "y sin causa legal,
responderá al comitente de los daños y perjuicios". -/
def respondePorEjecucion (ejecutaBien causaLegal : Bool) : Bool := !ejecutaBien && !causaLegal

/-- Art. 450: con provisión de fondos, "el comisionista no estará obligado a ejecutarla, aunque la
haya aceptado, mientras el comitente no provea la cantidad necesaria", y puede suspender cuando
se agote la provisión parcial. -/
def obligadoAEjecutar (requiereProvision : Bool) (necesario provisto : Centavos) : Bool :=
  !requiereProvision || decide (necesario ≤ provisto)

example : obligadoAEjecutar true 1000 500 = false := by decide

/-- Art. 451: debe comunicar las diferencias "en el plazo no mayor a ocho días contados a partir
de la fecha del acta de entrega - recepción". En los daños posteriores, el día inicial es aquel en
que se advierten (I-4204). -/
def comunicacionOportuna (diaInicial diaDeAviso : Nat) : Bool :=
  decide (diaDeAviso ≤ diaInicial + 8)

/-- Art. 451: "Si no lo hiciere, se presume que las mercaderías o los efectos estaban conformes
con lo expresado en la factura o en la carta de porte o conocimiento." Hacen falta las dos cosas:
"dejar constancia legal, en el acto," y comunicarlo a tiempo. -/
def presumeConformidad (dejoConstancia : Bool) (diaInicial : Nat) (diaDeAviso : Option Nat) :
    Bool :=
  !dejoConstancia ||
  match diaDeAviso with
  | some d => !comunicacionOportuna diaInicial d
  | none => true

example : presumeConformidad true 10 (some 18) = false ∧
    presumeConformidad true 10 (some 19) = true ∧ presumeConformidad false 10 (some 12) = true := by
  decide

/-- Art. 452: responde del deterioro o pérdida "que no provenga de caso fortuito ni de vicio
propio de la misma cosa o por transcurso del tiempo"; en este último caso se atiende a lo que
motivó la demora (I-4205). El daño es el valor de la cosa "en el lugar y en el tiempo en que
hubiere sobrevenido". -/
def indemnizacionPorPerdida (fortuito vicioPropio porElTiempo demoraImputable : Bool)
    (valorEnElLugarYTiempo : Centavos) : Centavos :=
  if fortuito || vicioPropio || (porElTiempo && !demoraImputable) then 0 else valorEnElLugarYTiempo

/-- Art. 453: "El comisionista se hace dueño del dinero y de los efectos al portador, recibidos
por cuenta del comitente; queda constituido deudor de ellos y responde de los riesgos, salvo
convención en contrario." -/
def respondeDelRiesgoDelDinero (convencionEnContrario : Bool) : Bool := !convencionEnContrario

/-- Art. 454: debe sujetarse a las instrucciones; si cumplirlas a la letra puede causar daño
grave, "podrá suspender la ejecución, dándole aviso en la primera oportunidad. En ningún caso
podrá obrar contra las disposiciones expresas y claras del comitente." -/
inductive Conducta where
  | cumplir
  | suspenderConAviso
  | obrarContraLoExpreso
  deriving Repr, DecidableEq

def conductaLicita (danioGrave : Bool) : Conducta → Bool
  | .cumplir => true
  | .suspenderConAviso => danioGrave
  | .obrarContraLoExpreso => false

theorem nunca_contra_lo_expreso (d : Bool) : conductaLicita d .obrarContraLoExpreso = false := rfl

/-- Art. 455: ante circunstancias no previstas, "podrá suspender la comisión siempre y cuando
comunique de tal hecho al comitente". -/
def puedeSuspenderPorImprevisto (arriesgada comunica : Bool) : Bool := arriesgada && comunica

/-! ## Arts. 457 y 458: delegación y conflicto -/

/-- Art. 457: sin autorización previa "responderá de la ejecución del delegado"; con autorización
sin persona designada, responde si delegó en persona "notoriamente incapaz o insolvente"
(I-4206). -/
def respondePorElDelegado (autorizado personaDesignada notoriamenteIncapaz : Bool) : Bool :=
  if !autorizado then true else !personaDesignada && notoriamenteIncapaz

theorem persona_designada_libera (i : Bool) : respondePorElDelegado true true i = false := rfl

/-- Art. 458: se prohíbe representar "en un mismo negocio intereses opuestos, sin consentimiento
expreso de los interesados". -/
def representacionPermitida (interesesOpuestos consentimientoDeTodos : Bool) : Bool :=
  !interesesOpuestos || consentimientoDeTodos

/-! ## Arts. 459 a 463: remuneración, cuentas e intereses -/

/-- Art. 459: el pago es el del contrato; "Ante defecto de acuerdo, la retribución se fijará
conforme a los usos de comercio o la costumbre mercantil del lugar donde el comisionista ejerza
su actividad." Si no los hay, la razonable de un mercado afín. -/
def retribucion (pactada delUso : Option Centavos) (razonable : Centavos) : Centavos :=
  pactada.getD (delUso.getD razonable)

theorem lo_pactado_prevalece (p : Centavos) (u : Option Centavos) (r : Centavos) :
    retribucion (some p) u r = p := rfl

/-- Art. 460: el comitente abona la comisión, provee fondos y, "Cuando no haya culpa atribuible al
comisionista", le indemniza los daños que le causó cumplirla. -/
def indemnizacionAlComisionista (culpaDelComisionista : Bool) (danios : Centavos) : Centavos :=
  if culpaDelComisionista then 0 else danios

/-- Art. 461: "Todas las economías y ventajas que consigna el comisionista en los negocios que
haga por cuenta ajena, las abonará al comitente." Abona lo que logró; si vendió por menos de lo
encargado, la diferencia va por los daños y perjuicios. -/
def alComitentePorVenta (_precioEncargado precioLogrado : Centavos) : Centavos := precioLogrado

theorem la_ventaja_es_del_comitente (e l : Nat) : alComitentePorVenta e l = l := rfl

/-- Art. 462, literal c: paga el saldo "empleando el medio que le hubiere designado; y a falta de
designación, del modo que fuere de uso en la plaza". -/
def medioDePago {α : Type} (designado : Option α) (usoDeLaPlaza : α) : α :=
  designado.getD usoDeLaPlaza

/-- Art. 463: los intereses sobre lo suplido corren desde la fecha del suplemento, "exceptuando el
tiempo en que, por no rendir oportunamente la cuenta, ocasionare él mismo la demora en el pago".
Días que ganan interés. -/
def diasConInteres (diaDelSuplemento diaDelPago diasDeDemoraPropia : Nat) : Nat :=
  diaDelPago - diaDelSuplemento - diasDeDemoraPropia

theorem la_demora_propia_no_suma (s p d : Nat) : diasConInteres s p d ≤ diasConInteres s p 0 := by
  unfold diasConInteres; omega

/-! ## Arts. 464 a 468: privilegio, propiedad y venta urgente -/

/-- Art. 464: el privilegio "no subsiste sino a condición de que las mercaderías o efectos hayan
sido puestos y permanezcan en poder o a disposición del comisionista", o en tránsito probado
con el conocimiento o carta de porte. Art. 465 da los mismos derechos al comisionista que
compró, por el precio pagado. -/
def tienePrivilegio (enSuPoderODisposicion enTransitoConCarta : Bool) : Bool :=
  enSuPoderODisposicion || enTransitoConCarta

/-- Art. 464: se paga "con preferencia a todos los acreedores del comitente, con excepción del
porteador, por el precio del transporte". Lo que cobra el comisionista del producto. -/
def cobroDelComisionista (producto transporte credito : Centavos) : Centavos :=
  min credito (producto - transporte)

theorem porteador_primero (p t c : Nat) (h : p ≤ t) : cobroDelComisionista p t c = 0 := by
  unfold cobroDelComisionista
  rw [Nat.sub_eq_zero_of_le h]
  exact Nat.min_zero c

/-- Art. 465: el comprador por cuenta ajena cubre "el precio que haya
pagado o deba pagar y por los intereses, comisión y gastos". -/
def creditoDelComprador (precio intereses comision gastos : Centavos) : Centavos :=
  precio + intereses + comision + gastos

/-- Art. 467: "Las mercaderías o efectos recibidos o comprados por el comisionista por cuenta del
comitente, pertenecen a éste; y los que expidiere, viajarán por cuenta y riesgo del comitente,
salvo que hubiere convención en contrario." -/
def riesgoDelViajeEsDelComitente (convencionEnContrario : Bool) : Bool := !convencionEnContrario

/-- Art. 468: si es tan urgente vender "para evitar la próxima pérdida o deterioro, que no haya
tiempo para esperar disposiciones especiales del comitente, deberá el comisionista hacer la venta
en almoneda". -/
def debeVenderEnAlmoneda (perdidaProxima hayTiempoDeConsultar : Bool) : Bool :=
  perdidaProxima && !hayTiempoDeConsultar

/-- Art. 469: con mercaderías iguales de varios comitentes "deberá distinguirlas con una
contramarca", y no puede alterar la marca "sin expresa autorización del comitente". -/
def alteracionDeMarcaLicita (autorizacionExpresa : Bool) : Bool := autorizacionExpresa

def exigeContramarca (comitentesDeLaMismaEspecie : Nat) : Bool :=
  decide (2 ≤ comitentesDeLaMismaEspecie)

/-! ## Arts. 470 a 474: ventas a plazo -/

/-- Art. 470: si vende "al nado" (léase al fiado, I-4207) sin autorización, el comitente puede
exigir el importe; no se opone a que observe el uso de la plaza, "de conceder cortos términos
para hacer los pagos de ventas consideradas al contado", si no hay orden en contrario. -/
def comitentePuedeExigirElImporte
    (autorizado usoDePlazaCortoTermino ordenEnContrario : Bool) : Bool :=
  !autorizado && !(usoDePlazaCortoTermino && !ordenEnContrario)

/-- Art. 471: aun autorizado a vender a plazo, "no podrá hacerlo a persona de insolvencia
declarada, ni exponer los intereses del comitente a riesgo manifiesto". -/
def ventaAPlazoPermitida (autorizado insolvenciaDeclarada riesgoManifiesto : Bool) : Bool :=
  autorizado && !insolvenciaDeclarada && !riesgoManifiesto

/-- Art. 472: al vender a plazo debe nombrar a los compradores, "y no haciéndolo, se entiende que
las ventas fueron al contado". -/
def seEntiendeAlContado (nombraCompradores : Bool) : Bool := !nombraCompradores

/-- Art. 473: responde por no cobrar "si no acredita que oportunamente usó de los medios legales
para conseguir el pago". -/
def respondePorNoCobrar (cobro usoMediosLegales : Bool) : Bool := !cobro && !usoMediosLegales

/-- Art. 474: con comisión de garantía, "deberá abonar al comitente las sumas debidas por ellas,
al vencimiento de los plazos". -/
def debeAlVencimiento (cobraGarantia : Bool) (sumaDebida cobrado : Centavos) : Centavos :=
  if cobraGarantia then sumaDebida else cobrado

/-! ## Art. 476: imputación de pagos -/

/-- Art. 476: "Si no se hubiere hecho la anotación" de la operación por la que se paga. Art. 476,
literales a y b: a prorrata de los créditos. Art. 476, literal c: primero los
vencidos y "el exceso, si hubiere, se distribuirá proporcionalmente entre los no vencidos". -/
def imputar (pago : Centavos) (vencidos noVencidos : List Centavos) :
    List Centavos × List Centavos :=
  let aVencidos := min pago vencidos.sum
  (repartir aVencidos vencidos, repartir (min (pago - aVencidos) noVencidos.sum) noVencidos)

/-- Con el redondeo al centavo, nunca se imputa más que lo pagado. -/
theorem imputar_no_pasa_del_pago (pago : Centavos) (v n : List Centavos) :
    (imputar pago v n).1.sum + (imputar pago v n).2.sum ≤ pago := by
  unfold imputar
  have h1 := repartir_sum_le (min pago v.sum) v
  have h2 := repartir_sum_le (min (pago - min pago v.sum) n.sum) n
  have h3 := Nat.min_le_left pago v.sum
  have h4 := Nat.min_le_left (pago - min pago v.sum) n.sum
  exact Nat.le_trans (Nat.add_le_add h1 h2) (by omega)

/-- Dos vencidos de 100 y 300 y uno por vencer de 200; se pagan 500. -/
example : imputar 500 [100, 300] [200] = ([100, 300], [100]) := by decide

/-! ## Arts. 477 a 479: revocación, caducidad y prescripción -/

/-- Art. 477: el comitente revoca en cualquier estado, pero "Quedan a su cargo los resultados de
todo lo hecho, hasta que el comisionista tenga conocimiento de la revocación o modificación." -/
def aCargoDelComitente (diaDelActo diaEnQueSupo : Nat) : Bool := decide (diaDelActo < diaEnQueSupo)

/-- Art. 477: "En caso de revocatoria, el comitente deberá cancelar las comisiones que estuviese
adeudando al comisionista." -/
def debeTrasRevocar (adeudado : Centavos) : Centavos := adeudado

inductive Hecho where
  | muerteDelComisionista
  | inhabilidadDelComisionista
  | muerteDelComitente
  deriving Repr, DecidableEq

/-- Art. 478: "La comisión caduca por el fallecimiento del comisionista, y por quedar éste
inhabilitado". "No termina la comisión por la muerte del comitente, aunque podrán revocarla los
herederos." -/
def termina : Hecho → Bool
  | .muerteDelComitente => false
  | _ => true

/-- Art. 479: las reclamaciones del comitente y del comisionista "prescriben en un año" y
"prescriben también en el mismo tiempo". Meses completos transcurridos. -/
def prescrita (meses : Nat) : Bool := decide (12 ≤ meses)

example : prescrita 11 = false ∧ prescrita 12 = true := by decide

end Comision

end LeyesEcuador.CodigoComercio
