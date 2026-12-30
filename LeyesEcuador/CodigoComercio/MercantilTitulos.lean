import LeyesEcuador.Basico

/-!
# Los títulos valores en general (Código de Comercio, Arts. 80 a 85, 87, 88, 90, 92 a 99, 103, 105 a 107, 110, 112 e innumerado-tras-112-1)

Autor: Daniel Sánchez

Los requisitos del título, el importe escrito de varias maneras, el pago parcial, el aval, la
suscripción sin poder y cómo circula cada clase de título. La copia es la de la última reforma del
13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-! ## Art. 80: los requisitos y las tasas -/

/-- Art. 80: un título debe mencionar el derecho que incorpora, con su objeto y valor, y llevar
"La firma, autógrafa o electrónica, de quién lo crea.", o un signo mecánico protocolizado que la
sustituya. La falta de fecha de creación, "y si la ley no dispone otra cosa, no lo anulará
y hará presumir iuris tantum que fue emitido en la misma fecha de vencimiento." La letra
y el pagaré sí exigen la fecha (Arts. 114 y 187). -/
structure RequisitosDelTitulo where
  mencionaDerechoYValor : Bool
  firmado : Bool
  signoProtocolizado : Bool
  fechaDeCreacion : Option Nat
  fechaDeVencimiento : Nat
  deriving Repr, DecidableEq

def cumpleRequisitosGenerales (t : RequisitosDelTitulo) : Bool :=
  t.mencionaDerechoYValor && (t.firmado || t.signoProtocolizado)

def fechaDeEmisionPresumida (t : RequisitosDelTitulo) : Nat :=
  t.fechaDeCreacion.getD t.fechaDeVencimiento

theorem sin_fecha_de_creacion_vale (v : Nat) :
    cumpleRequisitosGenerales ⟨true, true, false, none, v⟩ = true ∧
      fechaDeEmisionPresumida ⟨true, true, false, none, v⟩ = v := ⟨rfl, rfl⟩

/-- Las tasas van en milésimas de punto porcentual (10 % es 10000).

Art. 80: si el título no señala tasa y la obligación se funda en un mutuo o préstamo de consumo,
"se entenderá que la obligación devenga la tasa máxima de interés legal vigente". La tasa
excesiva se trata como si no se hubiera señalado. -/
def tasaDelTitulo (indicada : Option Nat) (fundadoEnMutuo : Bool) (maximaLegal : Nat) :
    Option Nat :=
  let supletoria := if fundadoEnMutuo then some maximaLegal else none
  match indicada with
  | some t => if t ≤ maximaLegal then some t else supletoria
  | none => supletoria

/-- Art. 80: desde la mora, la tasa máxima de mora "corresponderá al uno punto un (1.1) veces la
tasa legal antes indicada". -/
def tasaDeMora (tasaLegal : Nat) : Nat := tasaLegal * 11 / 10

/-- Art. 80: la indicación de intereses no puede superar la tasa máxima, "o caso contrario dicha
indicación se entenderá como no escrita". -/
theorem interes_excesivo_no_escrito (t max : Nat) (mutuo : Bool) (h : max < t) :
    tasaDelTitulo (some t) mutuo max = tasaDelTitulo none mutuo max := by
  have : ¬ t ≤ max := by omega
  simp [tasaDelTitulo, this]

theorem la_tasa_nunca_supera_la_maxima (i : Option Nat) (m : Bool) (max t : Nat)
    (h : tasaDelTitulo i m max = some t) : t ≤ max := by
  cases i with
  | none =>
    cases m <;> simp [tasaDelTitulo] at h
    omega
  | some u =>
    simp only [tasaDelTitulo] at h
    split at h
    · simp only [Option.some.injEq] at h; omega
    · cases m <;> simp at h
      omega

example : tasaDeMora 10000 = 11000 := by decide

/-! ## Arts. 81 a 83: lugar, blancos e importe -/

/-- Art. 81: el lugar de cumplimiento es el que señale el título; "Si no lo menciona, el lugar de
cumplimiento o ejercicio del derecho será el del domicilio del creador del título; y si tuviere
varios, el tenedor podrá elegir cualquiera de ellos." Si el título representa
mercaderías, "también podrá ejercerse la acción derivada del mismo en el lugar en que éstas deban
ser entregadas." Los lugares son identificadores. -/
def lugaresDeCumplimiento (señalados domiciliosDelCreador : List Nat)
    (entregaDeMercaderias : Option Nat) : List Nat :=
  (if señalados.isEmpty then domiciliosDelCreador else señalados) ++ entregaDeMercaderias.toList

example : lugaresDeCumplimiento [] [1, 2] none = [1, 2] := by decide
example : lugaresDeCumplimiento [3] [1, 2] (some 9) = [3, 9] := by decide

/-- Art. 82: los blancos "deberán ser llenados conforme a las instrucciones que el suscriptor haya
dejado." Sin instrucciones, el tenedor puede llenarlos "en tanto no se altere la naturaleza del
título o el alcance de la obligación que este representa." -/
def llenadoValido (hayInstrucciones conformeAEllas alteraNaturalezaOAlcance : Bool) : Bool :=
  if hayInstrucciones then conformeAEllas else !alteraNaturalezaOAlcance

example : llenadoValido true false false = false := by decide
example : llenadoValido false false false = true := by decide

/-- Art. 83: "La alusión a múltiples cifras en números y palabras, invalida la calidad del título de
crédito". Con una sola cifra en palabras y otra en números "valdrá, en caso de diferencia, por la
suma escrita en palabras." La letra de cambio tiene su propia regla (Art. 120; I-4006). Las
menciones repetidas invalidan aunque sean iguales (I-4621). -/
def importeDelTitulo (enPalabras enCifras : List Centavos) : Option Centavos :=
  match enPalabras, enCifras with
  | [p], [_] => some p
  | [p], [] => some p
  | [], [c] => some c
  | _, _ => none

example : importeDelTitulo [usd 100] [usd 900] = some (usd 100) := by decide
example : importeDelTitulo [usd 100, usd 200] [usd 100, usd 200] = none := by decide

/-! ## Arts. 84 y 85: exhibición, pago parcial y entrega -/

/-- Art. 84: "En caso de pago parcial, el título conservará su eficacia por la parte no pagada." -/
def saldoDelTitulo (importe pagado : Centavos) : Centavos := importe - pagado

/-- Art. 84: "El ejercicio del derecho consignado en un título valor requiere la exhibición de
éste." -/
def puedeEjercerElDerecho (exhibeTituloOCertificacion : Bool) : Bool := exhibeTituloOCertificacion

theorem el_saldo_y_lo_pagado_suman (i p : Nat) (h : p ≤ i) : saldoDelTitulo i p + p = i :=
  Nat.sub_add_cancel h

/-- Art. 85: el título "adquiere eficacia a partir de su entrega al tenedor, salvo los casos de
entrega realizada a terceros con finalidad de custodia o transporte." Si está en poder de persona
distinta del suscriptor, la entrega se presume. -/
def eficazElTitulo (enPoderDePersonaDistinta custodiaOTransporte entregaProbadaEnContra : Bool) :
    Bool :=
  enPoderDePersonaDistinta && !custodiaOTransporte && !entregaProbadaEnContra

example : eficazElTitulo true true false = false := by decide

/-! ## Arts. 87, 88 y 90: independencia de las firmas y solidaridad -/

/-- Art. 87: "Las circunstancias que invaliden la obligación de alguno o algunos de los signatarios,
no afectarán las obligaciones de los demás." Cada entrada dice si la firma obliga. -/
def signatariosObligados (obliga : List Bool) : Nat := (obliga.filter id).length

theorem una_firma_invalida_no_arrastra (l : List Bool) :
    signatariosObligados (false :: l) = signatariosObligados l := rfl

/-- Art. 88: los cedentes o quienes transfieran el título "deberán limitar su responsabilidad
mediante una leyenda que deberá constar en el mismo título o en una hoja adherida a éste" u otro
medio; si no, responden solidariamente. -/
def cedenteRespondeSolidariamente (limitoConLeyenda : Bool) : Bool := !limitoConLeyenda

/-- Art. 90: la reivindicación, el secuestro o el gravamen sobre los derechos del título "no surtirán
efectos si no comprenden el título mismo materialmente." -/
def afectacionSurteEfectos (comprendeElTitulo : Bool) : Bool := comprendeElTitulo

example : cedenteRespondeSolidariamente false = true := rfl
example : afectacionSurteEfectos false = false := rfl

/-! ## Arts. 92 a 96: la fianza y el aval del título -/

/-- Art. 92: la garantía "Se expresará con la fórmula por" fianza o aval "u otra equivalente y deberá
llevar la firma de quien lo presta. La sola firma puesta en el título, cuando no se le pueda atribuir
otra significación se tendrá como firma de avalista". -/
def firmaValeComoAval (firmado conFormula otraSignificacion : Bool) : Bool :=
  firmado && (conFormula || !otraSignificacion)

example : firmaValeComoAval true false false = true := by decide
example : firmaValeComoAval true false true = false := by decide
example : firmaValeComoAval false true false = false := by decide

/-- Art. 93: "A falta de mención de cantidad, el aval garantiza el importe total del título." Con
mención, garantiza a lo sumo ese importe. -/
def montoAvalado (indicado : Option Centavos) (importe : Centavos) : Centavos :=
  min (indicado.getD importe) importe

theorem sin_cantidad_avala_todo (i : Centavos) : montoAvalado none i = i := Nat.min_self i

/-- Art. 94: "El avalista quedará obligado en los términos que corresponderían al avalado y su
obligación será válida aun cuando la de este último no lo sea." -/
def avalistaDelTituloObligado (avalOtorgado _obligacionDelAvaladoValida : Bool) : Bool :=
  avalOtorgado

theorem la_nulidad_del_avalado_no_libera (a b c : Bool) :
    avalistaDelTituloObligado a b = avalistaDelTituloObligado a c := rfl

/-- Art. 95: con varios emisores, el aval debe indicar la persona avalada; "A falta de indicación
quedarán garantizadas las obligaciones de todas y cada una de las partes en el título y la obligación
será solidaria." -/
def avalados (indicado : Option Nat) (partes : List Nat) : List Nat :=
  match indicado with
  | some p => [p]
  | none => partes

example : avalados none [1, 2, 3] = [1, 2, 3] := rfl

/-- Art. 96: el avalista que paga adquiere los derechos "contra la persona garantizada y contra los
que sean responsables respecto de esta última por virtud del título." La lista va del primer
obligado al último; los responsables ante el avalado son los que lo preceden (I-4007). -/
def contraQuienesRepiteElAvalista (avalado : Nat) (cadena : List Nat) : List Nat :=
  cadena.takeWhile (· != avalado) ++ [avalado]

example : contraQuienesRepiteElAvalista 2 [1, 2, 3] = [1, 2] := by decide

/-! ## Arts. 97 a 99: quién suscribe por otro -/

/-- Art. 97: quien, con hechos positivos u omisiones graves, haya dado lugar a creer que un tercero
está autorizado "no podrá oponer la excepción de falta de representación en el suscriptor."

Art. 98: los representantes legales y apoderados "se reputarán autorizados por el solo hecho de su
nombramiento o mandato debidamente inscrito, para suscribir títulos valores a nombre de las
entidades que administren." -/
def representadoObligado (conPoderEscrito nombramientoInscrito dioLugarAlaApariencia
    ratifico : Bool) : Bool :=
  conPoderEscrito || nombramientoInscrito || dioLugarAlaApariencia || ratifico

/-- Art. 99: "Quien suscribe un título valor a nombre de otro sin poder para hacerlo, se obligará
personalmente como si hubiera obrado en nombre propio." La ratificación, expresa o tácita,
"transferirá a quien la hace las obligaciones del suscriptor, a partir de la fecha de la
suscripción." -/
def quienSeObliga (tienePoder ratificado representadoDioApariencia : Bool) : List Nat :=
  -- 0 es el representado y 1 es quien firma
  if tienePoder || ratificado || representadoDioApariencia then [0] else [1]

example : quienSeObliga false false false = [1] := by decide
example : quienSeObliga false true false = [0] := by decide

/-! ## Arts. 103, 105 y 110: las clases de título -/

inductive ClaseDeTitulo where
  | nominativo
  | aLaOrden
  | alPortador
  deriving Repr, DecidableEq

/-- Art. 110: "Son títulos al portador los que no designan a persona alguna como titular". "Los
títulos al portador sólo podrán expedirse en los casos expresamente autorizados por la ley. Los
títulos al portador creados en contravención a lo dispuesto en este artículo, no producirán efectos
como títulos valores." -/
def alPortadorProduceEfectos (autorizadoPorLaLey : Bool) : Bool := autorizadoPorLaLey

/-- Art. 103: "El título valor será nominativo cuando en él o en la norma que rige su creación se
exija la mención del beneficiario en el texto del documento."

Art. 105: los títulos a favor de determinada persona con la cláusula a la orden, de transferencia
por endoso, de ser negociables o su denominación específica "serán títulos a la orden."

Art. 110: también son al portador "los que contengan dicha mención o cláusula", aunque nombren a una
persona. -/
def claseDeTitulo (designaPersona clausulaAlPortador clausulaDeOrdenOEquivalente : Bool) :
    ClaseDeTitulo :=
  if !designaPersona || clausulaAlPortador then .alPortador
  else if clausulaDeOrdenOEquivalente then .aLaOrden
  else .nominativo

example : claseDeTitulo true false true = .aLaOrden := by decide
example : claseDeTitulo true true false = .alPortador := by decide
example : claseDeTitulo false false true = .alPortador := by decide

/-! ## Arts. 106 y 107: transferencia sin endoso -/

/-- Art. 106: transferido un título a la orden sin endoso, podrán ejercerse sus derechos "si se
demuestra que hubo una relación jurídica con el transferente o que se ha producido enriquecimiento
sin causa por parte de aquel." -/
def derechosSinEndoso (hayRelacionJuridica hayEnriquecimientoSinCausa : Bool) : Bool :=
  hayRelacionJuridica || hayEnriquecimientoSinCausa

/-- Art. 107: el endosante que paga puede repetir contra su endosante y los previos sin cláusula de
no responsabilidad y, "si acredita una serie ininterrumpida de endosos, podrá ejercer su acción en
contra del emisor." -/
def repiteContraElEmisor (serieIninterrumpida : Bool) : Bool := serieIninterrumpida

example : derechosSinEndoso false false = false := by decide
example : repiteContraElEmisor false = false := rfl

/-! ## Art. 112 e innumerado: la circulación -/

inductive ModoDeCirculacion where
  | endoso
  | cesionNotificada
  | merEntrega
  deriving Repr, DecidableEq

/-- Art. 112: "si están a la orden del beneficiario, por el endoso y en la forma y con los efectos
establecidos en este Código; si a favor o nominativos, por la cesión notificada a la parte obligada;
y, si al portador, por la mera entrega del título respectivo." -/
def modoDeCirculacion : ClaseDeTitulo → ModoDeCirculacion
  | .aLaOrden => .endoso
  | .nominativo => .cesionNotificada
  | .alPortador => .merEntrega

/-- Art. innumerado-tras-112-1: "No se negarán efectos jurídicos, validez ni fuerza ejecutoria a un
título valor por la sola razón de que esté en forma electrónica. Los títulos valor al portador no
serán susceptibles de emitirse ni existir de manera electrónica." -/
def validoEnFormaElectronica (clase : ClaseDeTitulo) (cumpleRequisitos : Bool) : Bool :=
  clase != .alPortador && cumpleRequisitos

example : validoEnFormaElectronica .aLaOrden true = true := by decide
example : validoEnFormaElectronica .alPortador true = false := by decide
example : modoDeCirculacion (claseDeTitulo true false false) = .cesionNotificada := by decide

end LeyesEcuador.CodigoComercio
