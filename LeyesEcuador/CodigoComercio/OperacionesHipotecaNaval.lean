import LeyesEcuador.Basico

/-!
# La hipoteca naval (Código de Comercio, Arts. 896 a 911 y 913)

Autor: Daniel Sánchez

Qué naves se hipotecan, cómo se constituye la hipoteca, qué cubre, cuándo se ejecuta, la venta
directa del acreedor y el reconocimiento de hipotecas sobre naves extranjeras. Los montos están en
centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Constitución (Arts. 896 a 898) -/

structure ActoHipotecario where
  naveInscrita : Bool
  escrituraPublica : Bool
  inscritaEnElRegistroDeNaves : Bool
  deriving Repr, DecidableEq

/-- Art. 896: "Las naves pueden ser objeto de hipoteca naval, siempre que se encuentren debidamente
inscritas en el registro de naves." Art. 897: "Las hipotecas navales no serán válidas ni oponibles a
terceros hasta que no se haya practicado su inscripción en el registro de naves respectivo." -/
def hipotecaValida (a : ActoHipotecario) : Bool :=
  a.naveInscrita && a.escrituraPublica && a.inscritaEnElRegistroDeNaves

theorem sin_inscripcion_no_hay_hipoteca (n e : Bool) : hipotecaValida ⟨n, e, false⟩ = false := by
  simp [hipotecaValida]

/-- Art. 897: "Asimismo, será necesaria la escritura pública para la inscripción de los actos y
contratos en cuya virtud se modifiquen o extingan las hipotecas." -/
def modificacionInscribible (escrituraPublica : Bool) : Bool := escrituraPublica

/-- Art. 898: otorgada fuera del Ecuador, "deberá, constar por escrito de fecha cierta, con las
firmas de sus otorgantes o la firma del notario o fedatario público que intervenga, autenticadas o
legalizadas por el cónsul competente o apostillada"; y contener "la información a que se refiere el
artículo siguiente." -/
def hipotecaExtranjeraSurteEfectos (fechaCierta firmasLegalizadasOApostilladas
    informacionDelArt899 : Bool) : Bool :=
  fechaCierta && firmasLegalizadasOApostilladas && informacionDelArt899

/-! ## Contenido del instrumento (Art. 899) -/

/-- Art. 899: "El instrumento de constitución de la hipoteca naval deberá contener:" las letras a) a
g). La letra g), "Los demás pactos válidos.", no exige nada por sí sola. -/
structure Instrumento where
  partes : Bool
  identificacionDeLaNave : Bool
  arqueoYCaracteristicas : Bool
  /-- Verdadero también si no hubo pacto sobre la extensión (I-4601). -/
  extensionDeLaGarantia : Bool
  fechaYNaturaleza : Bool
  montoPlazoYPago : Bool
  deriving Repr, DecidableEq

def instrumentoCompleto (i : Instrumento) : Bool :=
  i.partes && i.identificacionDeLaNave && i.arqueoYCaracteristicas && i.extensionDeLaGarantia &&
    i.fechaYNaturaleza && i.montoPlazoYPago

example : instrumentoCompleto ⟨true, true, true, true, true, false⟩ = false := by decide

/-! ## Extensión de la garantía (Arts. 900 a 902) -/

inductive Bien where
  | parteIntegrante
  | pertenenciaPermanente
  | materialAcopiado (identificadoEnElInstrumento : Bool)
  | ajeno
  deriving Repr, DecidableEq

/-- Art. 900: la hipoteca "se extiende de pleno derecho a las partes integrantes" y a las
pertenencias "afectos a su servicio en forma permanente." Art. 902: en la nave en construcción,
"salvo pacto en contrario", entran los materiales acopiados "con tal de que dichos materiales,
equipos o elementos sean suficientemente identificados en el instrumento de constitución de la
hipoteca." -/
def cubreLaHipoteca (enConstruccion pactoEnContrario : Bool) : Bien → Bool
  | .parteIntegrante | .pertenenciaPermanente => true
  | .materialAcopiado identificado => enConstruccion && !pactoEnContrario && identificado
  | .ajeno => false

example : cubreLaHipoteca true false (.materialAcopiado true) = true ∧
    cubreLaHipoteca true false (.materialAcopiado false) = false ∧
    cubreLaHipoteca false false (.materialAcopiado true) = false := by decide

/-- Art. 901: la nave en construcción exige "el hecho de haberse invertido al menos la tercera
parte de su valor presupuestado y el número de construcción asignado." Solo mira los
datos que sustituyen a los de la nave; los demás requisitos del Art. 899 siguen rigiendo. -/
def construccionHipotecable (invertido presupuesto : Nat) (astilleroYFechas numero : Bool) : Bool :=
  decide (presupuesto ≤ 3 * invertido) && astilleroYFechas && numero

example : construccionHipotecable 100 300 true true = true ∧
    construccionHipotecable 99 300 true true = false := by decide

/-! ## Prelación y persecución (Arts. 903 a 905) -/

/-- Art. 903: "La fecha y hora de inscripción de la hipoteca naval en el registro de naves
correspondiente determinará la prelación del crédito." Los instantes son de inscripción. -/
def prefiereA (inscripcion otra : Nat) : Bool := decide (inscripcion < otra)

theorem prelacion_no_es_mutua (a b : Nat) (h : prefiereA a b = true) : prefiereA b a = false := by
  simp [prefiereA] at *; omega

/-- Art. 904: el acreedor conserva el embargo y remate "aunque aquella haya pasado al dominio de un
tercero con justo título y de buena fe." -/
def puedeEmbargarYRematar (hipotecaInscrita _pasoAUnTercero : Bool) : Bool := hipotecaInscrita

theorem la_venta_no_libera (h : Bool) :
    puedeEmbargarYRematar h true = puedeEmbargarYRematar h false := rfl

inductive Indemnizacion where
  | daniosMateriales
  | averiaComunPorDanios
  | serviciosEnElMar
  | seguroPorPerdidaOAverias
  | otra
  deriving Repr, DecidableEq

/-- Art. 905: "Salvo que la nave hubiere sido reparada, el acreedor hipotecario podrá ejercer sus
derechos sobre los siguientes créditos de que sea titular el deudor". -/
def alcanzaElCredito (naveReparada : Bool) : Indemnizacion → Bool
  | .otra => false
  | _ => !naveReparada

/-! ## Ejecución, posesión y venta (Arts. 906 a 911) -/

structure Estado where
  vencioElCapital : Bool := false
  vencieronIntereses : Bool := false
  deudorInsolvente : Bool := false
  naveInutilizada : Bool := false
  condicionCumplida : Bool := false
  perdidaDeUnaDeVariasNaves : Bool := false
  pactoEnContrarioSobrePerdida : Bool := false

/-- Art. 906: "El acreedor hipotecario podrá ejercer su derecho contra la nave o naves gravadas en
cualquiera de los casos siguientes:" los seis de las letras a) a f); la f) vale "salvo pacto en
contrario." -/
def ejecutable (e : Estado) : Bool :=
  e.vencioElCapital || e.vencieronIntereses || e.deudorInsolvente || e.naveInutilizada ||
    e.condicionCumplida || (e.perdidaDeUnaDeVariasNaves && !e.pactoEnContrarioSobrePerdida)

example : ejecutable {} = false ∧ ejecutable { vencieronIntereses := true } = true ∧
    ejecutable { perdidaDeUnaDeVariasNaves := true, pactoEnContrarioSobrePerdida := true } = false :=
  by decide

/-- Art. 907: la posesión procede en los casos del Art. 906 y "cuando con su conducta el deudor
hipotecario ponga en peligro la nave hipotecada". -/
def puedeTomarPosesion (e : Estado) (poneEnPeligro : Bool) : Bool := ejecutable e || poneEnPeligro

structure Saldos where
  intereses : Nat
  gastos : Nat
  capital : Nat
  deriving Repr, DecidableEq

/-- Art. 907: "Los frutos de esta explotación deberán aplicarse primero a los intereses, a los
gastos y luego al capital, de acuerdo al rango de preferencia." Devuelve lo que queda debiendo. -/
def imputarFrutos (d : Saldos) (frutos : Nat) : Saldos :=
  ⟨d.intereses - frutos, d.gastos - (frutos - d.intereses),
    d.capital - (frutos - d.intereses - d.gastos)⟩

example : imputarFrutos ⟨100, 50, 1000⟩ 120 = ⟨0, 30, 1000⟩ := by decide

/-- El capital no baja mientras no se cubran intereses y gastos. -/
theorem capital_al_final (d : Saldos) (f : Nat) (h : f ≤ d.intereses + d.gastos) :
    (imputarFrutos d f).capital = d.capital := by
  simp only [imputarFrutos]; omega

/-- Art. 908: el acreedor en posesión que "abuse de ésta, es responsable de su pérdida o deterioro,
aun por caso fortuito o fuerza mayor." Sin abuso, el artículo no lo hace responder del fortuito. -/
def respondeElPoseedor (abusa culpa casoFortuito : Bool) : Bool := abusa || (culpa && !casoFortuito)

theorem con_abuso_responde_siempre (c f : Bool) : respondeElPoseedor true c f = true := by
  simp [respondeElPoseedor]

/-- Art. 909: con incumplimiento, quien tomó posesión "puede proceder a la venta directa de la nave
hipotecada en la forma pactada al constituirse la obligación." Sin pacto, solo la ejecución forzosa.
Art. 911: el segundo y siguientes "deberán obtener el consentimiento de todos los acreedores
hipotecarios que los precedan." -/
def puedeVenderDirectamente (incumplimiento tomoPosesion pactada : Bool)
    (consentimientosPrecedentes : List Bool) : Bool :=
  incumplimiento && tomoPosesion && pactada && consentimientosPrecedentes.all id

example : puedeVenderDirectamente true true true [] = true ∧
    puedeVenderDirectamente true true true [true, false] = false := by decide

/-- Art. 910: con otros gravámenes, consignar "el importe de la venta menos los gastos, dentro de
los tres días término siguientes al cobro de dicho precio." -/
def montoAConsignar (hayOtrosGravamenes : Bool) (precio gastos : Nat) : Nat :=
  if hayOtrosGravamenes then precio - gastos else 0

def consignacionOportuna (diasDeTerminoDesdeElCobro : Nat) : Bool :=
  decide (diasDeTerminoDesdeElCobro ≤ 3)

example : montoAConsignar true (usd 1000) (usd 100) = usd 900 ∧
    consignacionOportuna 4 = false := by decide

/-! ## Naves extranjeras (Art. 913) -/

/-- Art. 913: el reconocimiento exige "Que hayan sido constituidos e inscritos en un registro
público, de conformidad con la legislación del país", que el registro "sea de libre consulta por el
público", que "se pueda solicitar y obtener del registrador extractos y copias de sus asientos" y
que especifique los datos de la letra c). -/
def seReconoceHipotecaExtranjera (inscritaConformeASuLey registroDeLibreConsulta
    daExtractosYCopias registroConLosDatosMinimos : Bool) : Bool :=
  inscritaConformeASuLey && registroDeLibreConsulta && daExtractosYCopias &&
    registroConLosDatosMinimos

end LeyesEcuador.CodigoComercio.Operaciones
