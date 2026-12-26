import LeyesEcuador.Inquilinato.InquilinatoContrato

/-!
# Terminación y desahucio (Ley de Inquilinato, Arts. 30 a 35 y 37)

Autor: Daniel Sánchez

Art. 33:

> Cualquiera de las partes podrá efectuar el desahucio, notificándolo a la otra con al
> menos noventa días de anticipación a la fecha de expiración del contrato.

Antes del vencimiento, el arrendador solo termina el contrato por una causal del Art. 30. Al
vencer, cualquiera de las partes lo termina con un desahucio de noventa días; sin él, el contrato
se renueva.

Esta ley es especial y toma al Código Civil como supletorio (Art. 2). Lean prueba dónde se aparta
de él: noventa días de desahucio en vez de un período de pago (Código Civil, Arts. 1892 y 1917),
dos pensiones impagas en vez de una (Art. 1918) y una escritura inscrita para resistir la venta
del inmueble (Art. 1903).
-/

namespace LeyesEcuador.Inquilinato

open COGEP (Fecha ultimoDiaDelPlazo)
open CodigoCivil.Arrendamiento (Periodo Sucesor respetaElArriendo puedeHacerCesarPorMora
  anticipacionDelDesahucio anticipacionEnEdificios mesesDeRenovacionUrbana)

/-! ## Art. 30: causales del arrendador -/

/-- Causales del Art. 30, por sus letras. -/
inductive Causal where
  /-- a) Pensiones mensuales impagas al citarse la demanda. -/
  | faltaDePago (pensionesImpagasAlCitar : Nat)
  /-- b) Peligro de ruina en el local. -/
  | ruina (exigeReparacion : Bool)
  /-- c) Algazaras o reyertas del inquilino. -/
  | algazaras
  /-- d) Destino ilícito o distinto del convenido. -/
  | destinoIlicitoODistinto
  /-- e) Daños del inquilino en el edificio, conforme al Art. 7. -/
  | danos (usoIndebidoONegligente : Bool)
  /-- f) Subarriendo o traspaso. -/
  | subarriendo (autorizadoPorEscrito : Bool)
  /-- g) Obras del inquilino. -/
  | obras (autorizadas : Bool)
  /-- h) Demolición para nueva edificación. -/
  | demolicion (citacion fechaFijada : Fecha) (planosAprobados permisoMunicipal : Bool)
  /-- i) El propietario necesita ocupar el inmueble. -/
  | ocupacion (propietarioEsArrendatario tieneOtroInmueble : Bool)
  deriving Repr, DecidableEq

/-- Art. 30: el arrendador termina el contrato antes del plazo "sólo por una de las siguientes
causas". a) "Cuando la falta de pago de las dos pensiones locativas mensuales se hubieren
mantenido hasta la fecha en que se produjo la citación de la demanda al inquilino"; f)
subarriendo o traspaso "sin tener autorización escrita para ello"; g) "obras no autorizadas por
el arrendador"; h) demolición, citada "con tres meses de anticipación por lo menos, a la fecha
fijada" y "cuando se acompañen los planos aprobados y el permiso de la Municipalidad respectiva
para iniciar la obra"; i) ocupación por el propietario, "porque es arrendatario y no tiene otro
inmueble que ocupar". Art. 30, letra e): los daños valen "conforme a lo previsto en el Art. 7". Art. 7:
el arrendatario responde de los "derivados del uso indebido o negligente", suyo o de quienes usan el
inmueble con su consentimiento. -/
def causalProcede : Causal → Bool
  | .faltaDePago impagas => decide (2 ≤ impagas)
  | .ruina exigeReparacion => exigeReparacion
  | .algazaras => true
  | .destinoIlicitoODistinto => true
  | .danos usoIndebidoONegligente => usoIndebidoONegligente
  | .subarriendo autorizado => !autorizado
  | .obras autorizadas => !autorizadas
  | .demolicion citacion fechaFijada planos permiso =>
    (ultimoDiaDelPlazo citacion 3).noDespuesDe fechaFijada && planos && permiso
  | .ocupacion esArrendatario tieneOtro => esArrendatario && !tieneOtro

example : causalProcede (.demolicion ⟨2027, 1, 15⟩ ⟨2027, 4, 14⟩ true true) = false ∧
    causalProcede (.demolicion ⟨2027, 1, 15⟩ ⟨2027, 4, 15⟩ true true) = true ∧
    causalProcede (.ocupacion true true) = false := by decide

/-- El daño que no viene de un uso indebido o negligente no termina el contrato. -/
example : causalProcede (.danos false) = false ∧ causalProcede (.danos true) = true := by decide

/-- Pensiones que siguen impagas al citarse la demanda. Las que el inquilino depositó ante el
juez (Art. 53) cuentan como pagadas. -/
def pensionesImpagas (vencidas pagadas depositadas : Nat) : Nat := vencidas - (pagadas + depositadas)

/-- Pagar o depositar antes de la citación hasta deber una sola pensión quita la causal. -/
theorem pagar_antes_de_la_citacion {v p d : Nat} (h : v ≤ p + d + 1) :
    causalProcede (.faltaDePago (pensionesImpagas v p d)) = false := by
  unfold causalProcede pensionesImpagas
  exact decide_eq_false (by omega)

/-- La ley especial protege más al inquilino moroso que el Código Civil. Fuera del perímetro
urbano, el Art. 1918 del Código Civil deja terminar el arriendo por un solo período en mora
después de dos reconvenciones. El Art. 30 exige dos pensiones. -/
theorem una_pension_no_basta_como_en_el_codigo_civil :
    puedeHacerCesarPorMora 1 2 4 30 none = true ∧ causalProcede (.faltaDePago 1) = false := by
  decide

/-- Art. 30, letra h): si no empieza la demolición en la fecha fijada, el arrendador "pagará la
indemnización contemplada en el inciso segundo del Art. 6". La reforma de 2026 reescribió el Art. 6
y la desocupación, que estaba en ese inciso, pasó al tercero. La remisión se lee como hecha a la
desocupación, y el canon es el vigente al desocupar (I-3315). -/
def indemnizacionPorNoDemoler (canonAlDesocupar : Nat) (comenzoEnLaFecha : Bool) : Nat :=
  if comenzoEnLaFecha then 0 else multaAlArrendador canonAlDesocupar false (some canonAlDesocupar)

/-- Son tres cánones, los mismos que daría la remisión leída a la letra, que hoy lleva a la
reincidencia. -/
theorem no_demoler_cuesta_tres_canones (canon : Nat) :
    indemnizacionPorNoDemoler canon false = 3 * canon ∧
      indemnizacionPorNoDemoler canon false = multaAlArrendador canon true none :=
  ⟨rfl, rfl⟩

/-! ## Arts. 31 y 34: venta y remate -/

/-- Art. 31: "La transferencia de dominio del local arrendado termina el contrato de
arrendamiento", salvo dos casos. Si el arrendatario no es desahuciado "en el plazo de un mes
contado desde la fecha de transferencia de dominio, subsistirá el contrato"; el plazo va "desde
la fecha de inscripción en el Registro de la Propiedad, hasta el día que se cite la solicitud de
desahucio al inquilino". Y "Se respetarán los contratos celebrados por escritura pública,
inscrita en el Registro de la Propiedad del respectivo cantón." La citación anterior a la inscripción
no cuenta: todavía no hay traspaso. -/
def terminaPorTraspaso (escrituraInscrita : Bool) (inscripcion : Fecha)
    (citacion : Option Fecha) : Bool :=
  !escrituraInscrita &&
    citacion.any (fun c =>
      inscripcion.noDespuesDe c && c.noDespuesDe (ultimoDiaDelPlazo inscripcion 1))

/-- Art. 31: "el dueño dará al arrendatario un plazo de tres meses para la desocupación". Se
cuenta desde la citación del desahucio (I-3316). -/
def desocupacionPorTraspaso (citacion : Fecha) : Fecha := ultimoDiaDelPlazo citacion 3

/-- Venta inscrita el 10 de marzo de 2027. Citado el 10 de abril, el inquilino sale hasta el 10 de
julio; citado el 11 de abril, el contrato sigue con el nuevo dueño. -/
example : terminaPorTraspaso false ⟨2027, 3, 10⟩ (some ⟨2027, 4, 10⟩) = true ∧
    desocupacionPorTraspaso ⟨2027, 4, 10⟩ = ⟨2027, 7, 10⟩ ∧
    terminaPorTraspaso false ⟨2027, 3, 10⟩ (some ⟨2027, 4, 11⟩) = false := by decide

/-- Citar dos meses antes de inscribir la venta no termina el contrato; citar el mismo día, sí. -/
example : terminaPorTraspaso false ⟨2027, 3, 10⟩ (some ⟨2027, 1, 1⟩) = false ∧
    terminaPorTraspaso false ⟨2027, 3, 10⟩ (some ⟨2027, 3, 10⟩) = true := by decide

/-- El contrato resiste la venta por el solo título que tiene, sin contar con la demora del
comprador. -/
def respetadoPorElTitulo (escrituraPublica inscrita : Bool) : Bool := escrituraPublica && inscrita

/-- El contrato que el Art. 31 respeta por su título, también lo respeta el comprador del Código
Civil (Art. 1903, numeral 2). -/
theorem respetado_aqui_y_en_el_codigo_civil (e i : Bool) (h : respetadoPorElTitulo e i = true) :
    respetaElArriendo .tituloOneroso e i = true := by
  cases e <;> simp_all [respetadoPorElTitulo, respetaElArriendo]

/-- Al revés no vale. Con escritura sin inscribir, el comprador del Código Civil respeta el
arriendo y el del Art. 31 no. Y quien recibe por donación o herencia lo respeta siempre en el
Código Civil, mientras que el Art. 31 habla de toda transferencia de dominio (I-3317). -/
theorem el_codigo_civil_protege_mas_frente_a_la_venta :
    respetaElArriendo .tituloOneroso true false = true ∧
      respetaElArriendo .tituloLucrativo false false = true ∧
      respetadoPorElTitulo true false = false ∧ respetadoPorElTitulo false false = false := by
  decide

/-- Art. 34: con el inmueble embargado, no se puede "privar al arrendatario de la ocupación del
inmueble hasta que se verifique el remate". "En caso de remate, se aplicará lo dispuesto en el
Art. 31." La fecha del traspaso es la de inscripción de la adjudicación. -/
def terminaPorEmbargo (escrituraInscrita : Bool) (inscripcionDelRemate : Option Fecha)
    (citacion : Option Fecha) : Bool :=
  inscripcionDelRemate.any (fun r => terminaPorTraspaso escrituraInscrita r citacion)

/-- El embargo solo, sin remate, no saca a nadie. -/
theorem embargo_sin_remate (e : Bool) (c : Option Fecha) : terminaPorEmbargo e none c = false := rfl

/-! ## Art. 32: muerte del inquilino -/

/-- Art. 32: muerto el inquilino, el contrato subsiste para "los miembros de su familia y de las
personas legalmente a su cargo que hubieren vivido con él, siempre que éstos así lo desearen, y
constituyeren mandatario dentro del plazo de treinta días". Días desde la muerte. -/
def subsisteTrasLaMuerte (familiaOACargo vivianConEl loDesean : Bool)
    (diasHastaElMandatario : Option Nat) : Bool :=
  familiaOACargo && vivianConEl && loDesean && diasHastaElMandatario.any (fun d => decide (d ≤ 30))

example : subsisteTrasLaMuerte true true true (some 30) = true ∧
    subsisteTrasLaMuerte true true true (some 31) = false ∧
    subsisteTrasLaMuerte true false true (some 5) = false := by decide

/-! ## Arts. 33 y 33.1: desahucio y renovación -/

/-- Art. 33: noventa días de anticipación mínima. -/
def diasDeDesahucio : Nat := 90

/-- Art. 33: el desahucio va "con al menos noventa días de anticipación a la fecha de expiración
del contrato". "Si ninguna de las partes efectuare el desahucio dentro del plazo establecido, el
contrato se entenderá renovado en las mismas condiciones." "Durante el período de renovación,
cualquiera de las partes podrá dar por terminada la relación arrendaticia mediante desahucio,
observando los plazos establecidos en este artículo." Día en que termina el contrato, dados el
día de expiración del plazo y el de la notificación. En la renovación termina noventa días
después de notificado, sin esperar a que se cumpla otro plazo entero (I-3318). `none` si el
desahucio fue tardío y el contrato se renovó: hace falta uno nuevo. -/
def diaDeTerminacion (expiracion notificacion : Nat) : Option Nat :=
  if notificacion + diasDeDesahucio ≤ expiracion then some expiracion
  else if expiracion < notificacion then some (notificacion + diasDeDesahucio)
  else none

/-- Contrato de dos años (730 días). Avisado el día 640 termina el 730; avisado el 641 se renueva;
avisado el 800, ya renovado, termina el 890. -/
example : diaDeTerminacion 730 640 = some 730 ∧ diaDeTerminacion 730 641 = none ∧
    diaDeTerminacion 730 800 = some 890 := by decide

/-- Nadie sale con menos de noventa días de aviso ni antes de que se cumpla el plazo. -/
theorem siempre_noventa_dias {e n t : Nat} (h : diaDeTerminacion e n = some t) :
    n + 90 ≤ t ∧ e ≤ t := by
  simp only [diaDeTerminacion, diasDeDesahucio] at h
  by_cases h1 : n + 90 ≤ e
  · simp [h1] at h; omega
  · by_cases h2 : e < n
    · simp [h1, h2] at h; omega
    · simp [h1, h2] at h

/-- El desahucio en regla del arrendador, con el plazo legal o contractual. El plazo que cuenta es
el del Art. 28: dos años si el arrendatario cumple y no está exceptuado. `diasPorMes` convierte
los meses a días. -/
theorem desahuciado_no_sale_antes_de_dos_anios {n t diasPorMes : Nat} (pactados : Nat)
    (h : diaDeTerminacion (mesesQuePuedeQuedarse pactados none true * diasPorMes) n = some t) :
    24 * diasPorMes ≤ t := by
  have h1 := (siempre_noventa_dias h).2
  have h2 := Nat.mul_le_mul_right diasPorMes (al_menos_dos_anios pactados none rfl)
  omega

/-- Art. 33.1: el notario notifica y deja constancia "de la fecha en que el desahucio surtirá
efectos". "La notificación del desahucio no extinguirá las obligaciones contractuales de las
partes, las cuales se mantendrán vigentes hasta la fecha en que este surta efectos." El canon
corre hasta ese día. -/
def debeCanon (expiracion notificacion dia : Nat) : Bool :=
  match diaDeTerminacion expiracion notificacion with
  | some termina => decide (dia ≤ termina)
  | none => true

/-- Días que puede tener, como máximo, un período de pago. -/
def diasDelPeriodo : Periodo → Nat
  | .dia => 1
  | .semana => 7
  | .mes => 31
  | .anio => 366

/-- La ley especial desplaza al Código Civil: con pago diario, semanal o mensual, los noventa días
del Art. 33 dan más tiempo que el desahucio de los Arts. 1892 y 1917 del Código Civil. Solo con
pago anual el Código Civil pediría más. -/
theorem desahucio_mas_largo_que_el_civil :
    (∀ p : Periodo, p ≠ .anio →
      diasDelPeriodo (anticipacionDelDesahucio p) < diasDeDesahucio ∧
        diasDelPeriodo (anticipacionEnEdificios p) < diasDeDesahucio) ∧
      diasDeDesahucio < diasDelPeriodo (anticipacionDelDesahucio .anio) := by
  refine ⟨?_, by decide⟩
  intro p hp
  cases p
  · decide
  · decide
  · decide
  · exact absurd rfl hp

/-- Meses de la renovación del Art. 33: los del contrato, "en las mismas condiciones" (I-3318). -/
def mesesDeRenovacion (mesesDelContrato : Nat) : Nat := mesesDelContrato

/-- La renovación tácita del Art. 1897 del Código Civil dura hasta tres meses, "salvo" lo que diga
la Ley de Inquilinato. La del Art. 33 es más larga en todo contrato de más de tres meses. -/
theorem renovacion_mas_larga_que_la_civil (meses pagados : Nat) (h : 3 < meses) :
    mesesDeRenovacionUrbana pagados < mesesDeRenovacion meses := by
  unfold mesesDeRenovacionUrbana mesesDeRenovacion
  omega

/-! ## Art. 35: contratos verbales o sin plazo -/

/-- Art. 35: en los contratos "escritos sin fijación de plazo y en los verbales, el arrendatario
podrá dar por terminado el contrato de arrendamiento, en cualquier tiempo, previo aviso al
arrendador con anticipación de un mes, por lo menos". Rigen "las mismas excepciones contenidas
en los literales a), b), c) del Art. 28", que desde la reforma de 2026 son sus numerales 1 a 3.
Es solo del arrendatario; el arrendador usa los noventa días (I-3319). -/
def puedeIrseConUnMes (verbalOSinPlazo : Bool) (e : Option Excepcion) (aviso salida : Fecha) :
    Bool :=
  verbalOSinPlazo && !estaExceptuado e && (ultimoDiaDelPlazo aviso 1).noDespuesDe salida

example : puedeIrseConUnMes true none ⟨2027, 5, 31⟩ ⟨2027, 6, 30⟩ = true ∧
    puedeIrseConUnMes true none ⟨2027, 5, 31⟩ ⟨2027, 6, 29⟩ = false ∧
    puedeIrseConUnMes false none ⟨2027, 5, 31⟩ ⟨2027, 12, 31⟩ = false := by decide

/-- El mes de aviso del Art. 35 es el mismo del Código Civil cuando se paga por meses. -/
theorem un_mes_como_en_el_codigo_civil : anticipacionDelDesahucio .mes = Periodo.mes := rfl

/-! ## Art. 37: opción de compra -/

/-- Art. 37: "El inquilino que ocupa ininterrumpidamente por 15 años o más un inmueble destinado
exclusivamente a vivienda, vivienda-taller o negocio-vivienda, tendrá la primera opción de
compra del mismo, en igualdad de condiciones de otros oferentes." Solo "cuando el propietario
del inmueble decida venderlo por su propia voluntad". -/
def primeraOpcionDeCompra (mesesSinInterrupcion : Nat) (uso : Uso) (ventaVoluntaria : Bool)
    (ofertaDelInquilino mejorOferta : Nat) : Bool :=
  decide (180 ≤ mesesSinInterrupcion) && uso.incluyeVivienda && ventaVoluntaria &&
    decide (mejorOferta ≤ ofertaDelInquilino)

/-- Con 15 años e igual oferta, prefiere el inquilino. En un remate, no hay opción. -/
example : primeraOpcionDeCompra 180 .vivienda true (usd 50000) (usd 50000) = true ∧
    primeraOpcionDeCompra 179 .vivienda true (usd 50000) (usd 50000) = false ∧
    primeraOpcionDeCompra 240 .vivienda false (usd 50000) (usd 50000) = false := by decide

end LeyesEcuador.Inquilinato
