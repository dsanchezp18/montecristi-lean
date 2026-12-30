import LeyesEcuador.Basico

/-!
# Comerciantes, actos de comercio y empresa (Código de Comercio, Arts. 2, 4 a 6, 8, 10 a 13 y 15)

Autor: Daniel Sánchez

Quién es comerciante y quién no, cuándo se presume que alguien ejerce el comercio, qué requisitos
tiene la costumbre mercantil y qué fuente suple lo que el Código no regula. La copia es la de la
última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-! ## Art. 2: los comerciantes -/

/-- Quién se examina como posible comerciante. -/
inductive AspiranteAComerciante where
  | personaNatural (capazDeContratar habitual : Bool)
  | sociedadMercantilEcuatoriana
  | sociedadExtranjera (ejerceActosEnElPais : Bool)
  deriving Repr, DecidableEq

/-- Art. 2: "Las personas naturales que, teniendo capacidad legal para contratar, hacen del
comercio su ocupación habitual" y las sociedades que el artículo enumera. -/
def esComerciante : AspiranteAComerciante → Bool
  | .personaNatural capaz habitual => capaz && habitual
  | .sociedadMercantilEcuatoriana => true
  | .sociedadExtranjera ejerce => ejerce

/-- Art. 4: "Las personas que ejecuten ocasionalmente operaciones mercantiles no se considerarán
comerciantes, pero estarán sujetas a lo dispuesto en este Código en cuanto a dichas
operaciones." Devuelve si es comerciante y si el Código rige la operación. -/
def operacionOcasional : Bool × Bool := (false, true)

theorem quien_no_es_habitual_no_es_comerciante (capaz : Bool) :
    esComerciante (.personaNatural capaz false) = false := by
  simp [esComerciante]

example : operacionOcasional = (false, true) := rfl

/-! ## Art. 5: las fuentes que suplen -/

/-- Art. 5: "En los casos no regulados expresamente, se aplicarán por analogía las normas de este
Código y, en su defecto, las del Código Civil." -/
inductive FuenteSupletoria where
  | analogiaDelCodigoDeComercio
  | codigoCivil
  deriving Repr, DecidableEq

def fuenteSupletoria (hayNormaAnaloga : Bool) : FuenteSupletoria :=
  if hayNormaAnaloga then .analogiaDelCodigoDeComercio else .codigoCivil

example : fuenteSupletoria true = .analogiaDelCodigoDeComercio := rfl
example : fuenteSupletoria false = .codigoCivil := rfl

/-! ## Art. 6: la costumbre mercantil -/

/-- Art. 6: "La costumbre mercantil suple el silencio de la ley siempre que los hechos que la
constituyan sean uniformes, públicos, generalmente ejecutados en la República del Ecuador, o en una
determinada localidad y sean ampliamente conocidos y regularmente observados por las partes en
operaciones del mismo tipo en el tráfico mercantil del que se trate por el plazo mínimo de cinco
años." -/
def costumbreSupleLaLey (leyCalla uniforme publica general conocidaYObservada : Bool)
    (aniosDeObservancia : Nat) : Bool :=
  leyCalla && uniforme && publica && general && conocidaYObservada && decide (5 ≤ aniosDeObservancia)

/-- La prueba de la costumbre, que toca a quien la invoca. -/
inductive PruebaDeCostumbre where
  /-- Testigos: cuántos son comerciantes idóneos inscritos en el Registro Mercantil. -/
  | testigos (comerciantesInscritos : Nat) (danRazon : Bool)
  /-- Decisiones judiciales definitivas: años entre cada una y el hecho controvertido. -/
  | decisiones (aniosAntesDelHecho : List Nat)
  deriving Repr, DecidableEq

/-- Art. 6: con testigos "estos deberán ser por lo menos cinco comerciantes idóneos inscritos en el
Registro Mercantil"; con decisiones judiciales, "se requerirá que éstas hayan sido expedidas dentro
de los 5 años anteriores al hecho controvertido." Dos decisiones es el mínimo (I-4000). -/
def pruebaSuficiente : PruebaDeCostumbre → Bool
  | .testigos n razon => decide (5 ≤ n) && razon
  | .decisiones antes => decide (2 ≤ (antes.filter (fun a => decide (a ≤ 5))).length)

example : pruebaSuficiente (.testigos 4 true) = false := by decide
example : pruebaSuficiente (.testigos 5 true) = true := by decide
example : pruebaSuficiente (.decisiones [1, 6]) = false := by decide
example : pruebaSuficiente (.decisiones [1, 5]) = true := by decide

theorem costumbre_reciente_no_suple (a b c d e : Bool) (n : Nat) (h : n < 5) :
    costumbreSupleLaLey a b c d e n = false := by
  have : decide (5 ≤ n) = false := by simp; omega
  simp [costumbreSupleLaLey, this]

/-! ## Art. 8: letras, pagarés y libranzas -/

/-- Los tres documentos del literal l) del Art. 8. -/
inductive DocumentoDeCambio where
  | letraOPagare
  | remesaPorContratoDeCambio
  | libranza (entreComerciantes : Bool) (suscriptorPorActoDeComercio : Bool)
  deriving Repr, DecidableEq

/-- Art. 8: "Todo lo concerniente a letras de cambio o pagarés a la orden, aún entre no
comerciantes; las remesas de dinero de una plaza a otra, hechas en virtud de un contrato de cambio,
y todo lo concerniente a libranzas entre comerciantes solamente, o por actos de comercio de parte
del que suscribe la libranza". -/
def esActoDeComercio : DocumentoDeCambio → Bool
  | .letraOPagare => true
  | .remesaPorContratoDeCambio => true
  | .libranza comerciantes porComercio => comerciantes || porComercio

example : esActoDeComercio (.libranza false false) = false := by decide
example : esActoDeComercio (.libranza false true) = true := by decide

/-! ## Arts. 10 a 12: quién queda sujeto al Código -/

/-- Art. 11: no son comerciantes "Los agentes económicos que ejercen una profesión liberal", quienes
se dedican a actividades intelectuales, literarias, científicas y artísticas, los artesanos y
"Los que se retiran de forma definitiva de la actividad comercial." -/
inductive Exclusion where
  | profesionLiberal
  | actividadIntelectualOArtistica
  | artesano
  | retiroDefinitivo
  deriving Repr, DecidableEq

/-- Art. 10: se consideran comerciantes quienes lo son según este Código, las sociedades
controladas, las unidades con patrimonio independiente "que desarrollen actividades mercantiles" y
"Las personas naturales que se dedican a actividades agropecuarias, manufactureras,
agroindustriales, entre otras; y que, por el volumen de su actividad, tienen la obligación de llevar
contabilidad". La exclusión del Art. 11 prevalece (I-4001). -/
def quedaSujetoComoComerciante (comercianteSegunArt2 sociedadControlada
    unidadConPatrimonioPropio desarrollaActividadMercantil
    agropecuarioObligadoAContabilidad : Bool)
    (exclusion : Option Exclusion) : Bool :=
  exclusion.isNone &&
    (comercianteSegunArt2 || sociedadControlada ||
      (unidadConPatrimonioPropio && desarrollaActividadMercantil) ||
      agropecuarioObligadoAContabilidad)

theorem artesano_no_es_comerciante (a b c d e : Bool) :
    quedaSujetoComoComerciante a b c d e (some .artesano) = false := by
  simp [quedaSujetoComoComerciante]

/-- Art. 12: "Para todos los efectos legales se presume que una persona ejerce el comercio en
cualquiera de los siguientes casos": establecimiento abierto al público, o anuncio al público como
comerciante u oferta de bienes o servicios. -/
def presumeQueComercia (establecimientoAbierto seAnuncia : Bool) : Bool :=
  establecimientoAbierto || seAnuncia

example : presumeQueComercia false true = true := by decide
example : presumeQueComercia false false = false := by decide

/-! ## Art. 13: deberes y el registro tributario -/

/-- Art. 13: inscribirse en el RUC es un deber, pero "La falta de este registro no resta naturaleza
mercantil a los actos realizados por un comerciante o empresario, siempre que los mismos reúnan los
requisitos contenidos en este Código". -/
def actoEsMercantil (reuneRequisitos _inscritoEnElRuc : Bool) : Bool := reuneRequisitos

theorem el_ruc_no_quita_mercantilidad (r : Bool) :
    actoEsMercantil r true = actoEsMercantil r false := rfl

/-! ## Art. 15: lo que integra la empresa -/

/-- Art. 15: forman parte de la empresa "Los derechos y obligaciones derivados de las actividades
emprendidas, siempre que no provengan de contratos celebrados exclusivamente en consideración al
titular de la empresa y que atañan a él como individuo particular". -/
def derechoIntegraLaEmpresa (deActividadEmprendida personalisimo atañeAlIndividuo : Bool) : Bool :=
  deActividadEmprendida && !(personalisimo && atañeAlIndividuo)

example : derechoIntegraLaEmpresa true true true = false := by decide
example : derechoIntegraLaEmpresa true false false = true := by decide

end LeyesEcuador.CodigoComercio
