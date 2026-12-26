import LeyesEcuador.LOPDP.LopdpSensibles

/-!
# Territorio, bases de legitimidad y consentimiento (LOPDP, Arts. 3, 7, 8 y 9)

Autor: Daniel Sánchez

El Art. 3 dice con qué conexión con el Ecuador se aplica la ley. El Art. 7 da ocho bases para tratar
datos personales y basta una. El Art. 8 fija cuándo el consentimiento es válido, qué finalidades cubre
y qué pasa al revocarlo. El Art. 9 pone condiciones al interés legítimo.

Lean prueba que revocar el consentimiento no vuelve ilícito lo que se hizo antes, que revocarlo no
detiene un tratamiento con otra base, y que un dato sensible necesita además una excepción del Art. 26.

Qué es un interés legítimo, qué es necesario o qué está viciado lo decide quien aplica la ley; el
modelo lo recibe como dato. Las lecturas que el texto no fija son I-1812 e I-1813 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

/-! ## Art. 3: ámbito territorial -/

/-- Las conexiones de un tratamiento con el Ecuador. -/
structure Conexion where
  /-- Art. 3, numeral 1: el tratamiento se hace "en cualquier parte del territorio nacional". -/
  tratamientoEnElPais : Bool := false
  /-- Art. 3, numeral 2: quien trata los datos está "domiciliado en cualquier parte del territorio
  nacional". -/
  domiciliadoEnElPais : Bool := false
  /-- Art. 3, numeral 3: los datos son "de titulares que residan en el Ecuador". -/
  titularResideEnElPais : Bool := false
  /-- Art. 3, numeral 3: "La oferta de bienes o servicios a dichos titulares, independientemente de si a
  estos se les requiere su pago". -/
  ofreceBienesOServicios : Bool := false
  /-- Art. 3, numeral 3: "control de su comportamiento, en la medida en que este tenga lugar en el
  Ecuador". -/
  controlaComportamientoEnElPais : Bool := false
  /-- Art. 3, numeral 4: la ley nacional es aplicable "en virtud de un contrato o de las regulaciones
  vigentes del derecho internacional público". -/
  porContratoODerechoInternacional : Bool := false
  deriving Repr, DecidableEq

/-- Art. 3: "se aplicará la presente Ley cuando" se dé una de las cuatro conexiones. Los numerales 3 y
4 hablan de quien no está en el Ecuador; quien está domiciliado ya entra por el numeral 2 (I-1812). -/
def aplicaPorTerritorio (c : Conexion) : Bool :=
  c.tratamientoEnElPais || c.domiciliadoEnElPais ||
    (!c.domiciliadoEnElPais && c.titularResideEnElPais &&
      (c.ofreceBienesOServicios || c.controlaComportamientoEnElPais)) ||
    (!c.domiciliadoEnElPais && c.porContratoODerechoInternacional)

/-- Que los numerales 3 y 4 exijan estar fuera del Ecuador no cambia el resultado: si está dentro, basta
el numeral 2. -/
theorem estar_fuera_no_cambia (c : Conexion) :
    aplicaPorTerritorio c =
      (c.tratamientoEnElPais || c.domiciliadoEnElPais ||
        (c.titularResideEnElPais && (c.ofreceBienesOServicios || c.controlaComportamientoEnElPais)) ||
        c.porContratoODerechoInternacional) := by
  obtain ⟨a, b, r, o, k, p⟩ := c
  cases a <;> cases b <;> cases r <;> cases o <;> cases k <;> cases p <;> rfl

/-- Una empresa extranjera sin domicilio aquí que ofrece un servicio gratuito a residentes en el Ecuador
queda sujeta a la ley. Si solo tiene un titular residente, sin oferta ni control, no. -/
example : aplicaPorTerritorio { titularResideEnElPais := true, ofreceBienesOServicios := true } = true ∧
    aplicaPorTerritorio { titularResideEnElPais := true } = false := by decide

/-! ## Art. 8: consentimiento -/

/-- Las cuatro cualidades que pide el Art. 8. -/
structure Consentimiento where
  /-- Art. 8, numeral 1: "Libre, es decir, cuando se encuentre exenta de vicios del consentimiento". -/
  libre : Bool
  /-- Art. 8, numeral 2: "Específica, en cuanto a la determinación concreta de los medios y fines del
  tratamiento". -/
  especifica : Bool
  /-- Art. 8, numeral 3: "Informada, de modo que cumpla con el principio de transparencia". -/
  informada : Bool
  /-- Art. 8, numeral 4: "Inequívoca, de manera que no presente dudas sobre el alcance de la
  autorización otorgada por el titular." -/
  inequivoca : Bool
  /-- Día en que se otorgó. -/
  otorgado : Nat
  /-- Día en que se revocó, si se revocó. -/
  revocado : Option Nat := none
  /-- Finalidades para las que consta otorgado, numeradas. -/
  finalidades : List Nat
  deriving Repr, DecidableEq

/-- Art. 8: "El consentimiento será válido, cuando la manifestación de la voluntad sea" libre,
específica, informada e inequívoca. Las cuatro a la vez. -/
def consentimientoValido (c : Consentimiento) : Bool :=
  c.libre && c.especifica && c.informada && c.inequivoca

/-- El consentimiento está vigente el día `dia`. Art. 8: "El consentimiento podrá revocarse en cualquier
momento sin que sea necesaria una justificación". Desde el día de la revocación ya no ampara. -/
def consentimientoVigente (c : Consentimiento) (dia : Nat) : Bool :=
  decide (c.otorgado ≤ dia) &&
    match c.revocado with
    | none => true
    | some r => decide (dia < r)

/-- Art. 8: si el consentimiento se invoca "para una pluralidad de finalidades será preciso que conste
que dicho consentimiento se otorga para todas ellas". -/
def cubreFinalidades (c : Consentimiento) (pretendidas : List Nat) : Bool :=
  pretendidas.all c.finalidades.contains

/-- El consentimiento ampara un tratamiento hecho el día `dia` para esas finalidades. -/
def consentimientoAmpara (c : Consentimiento) (pretendidas : List Nat) (dia : Nat) : Bool :=
  consentimientoValido c && consentimientoVigente c dia && cubreFinalidades c pretendidas

/-- Art. 8: "El tratamiento realizado antes de revocar el consentimiento es lícito, en virtud de que este
no tiene efectos retroactivos." Revocar el día `r` no cambia nada de lo anterior. -/
theorem revocar_no_es_retroactivo (c : Consentimiento) (fs : List Nat) {r dia : Nat} (h : dia < r)
    (hc : c.revocado = none) :
    consentimientoAmpara { c with revocado := some r } fs dia = consentimientoAmpara c fs dia := by
  simp [consentimientoAmpara, consentimientoValido, consentimientoVigente, cubreFinalidades, hc, h]

/-- Desde la revocación, el consentimiento ya no ampara nada. -/
theorem revocado_no_ampara (c : Consentimiento) (fs : List Nat) {r dia : Nat} (h : r ≤ dia) :
    consentimientoAmpara { c with revocado := some r } fs dia = false := by
  simp [consentimientoAmpara, consentimientoVigente, Nat.not_lt.mpr h]

/-- Consentir para la finalidad 1 no autoriza a usar los datos también para la 2. -/
example : let c : Consentimiento := ⟨true, true, true, true, 0, none, [1]⟩
    consentimientoAmpara c [1] 5 = true ∧ consentimientoAmpara c [1, 2] 5 = false := by decide

/-! ## Arts. 7 y 9: bases de legitimidad -/

/-- Las bases que se invocan para un tratamiento. Cada campo dice si se cumple esa base con sus
condiciones. -/
structure Bases where
  /-- Art. 7, numeral 1: "Por consentimiento del titular para el tratamiento de sus datos personales, para
  una o varias finalidades especificas". -/
  consentimiento : Bool := false
  /-- Art. 7, numeral 2: "en cumplimiento de una obligación legal". -/
  obligacionLegal : Bool := false
  /-- Art. 7, numeral 3: "por orden judicial, debiendo observarse los principios de la presente Ley". -/
  ordenJudicial : Bool := false
  /-- Art. 7, numeral 4: "una misión realizada en interés público o en el ejercicio de poderes públicos
  conferidos al responsable". -/
  misionPublica : Bool := false
  /-- Art. 7, numeral 4: "derivados de una competencia atribuida por una norma con rango de ley". -/
  competenciaPorLey : Bool := false
  /-- Art. 7, numeral 5: "Para la ejecución de medidas precontractuales a petición del titular o para el
  cumplimiento de obligaciones contractuales". -/
  contrato : Bool := false
  /-- Art. 7, numeral 6: "Para proteger intereses vitales del interesado o de otra persona natural, como su
  vida, salud o integridad". -/
  interesesVitales : Bool := false
  /-- Art. 7, numeral 7: datos "que consten en bases de datos de acceso público". -/
  baseDeAccesoPublico : Bool := false
  /-- Art. 7, numeral 8: "Para satisfacer un interés legítimo del responsable de tratamiento o de
  tercero". -/
  interesLegitimo : Bool := false
  /-- Art. 7, numeral 8: "siempre que no prevalezca el interés o derechos fundamentales de los
  titulares". -/
  prevaleceElTitular : Bool := false
  deriving Repr, DecidableEq

/-- Las bases distintas del consentimiento. -/
def otraBase (b : Bases) : Bool :=
  b.obligacionLegal || b.ordenJudicial || (b.misionPublica && b.competenciaPorLey) || b.contrato ||
    b.interesesVitales || b.baseDeAccesoPublico || (b.interesLegitimo && !b.prevaleceElTitular)

/-- Art. 7: "El tratamiento será legítimo y lícito si se cumple con alguna de las siguientes
condiciones". Basta una. -/
def tratamientoLegitimo (b : Bases) : Bool := b.consentimiento || otraBase b

/-- Sin consentimiento, el tratamiento puede seguir si tiene otra base: revocar no siempre lo detiene. -/
theorem sin_consentimiento_queda_la_otra (b : Bases) :
    tratamientoLegitimo { b with consentimiento := false } = otraBase b := by
  simp [tratamientoLegitimo, otraBase]

/-- El interés legítimo cede si prevalecen los derechos del titular; las demás bases no dependen de esa
comparación. -/
example : tratamientoLegitimo { interesLegitimo := true, prevaleceElTitular := true } = false ∧
    tratamientoLegitimo { contrato := true, prevaleceElTitular := true } = true := by decide

/-- La base legal que exige el Art. 7 y, si el dato es sensible, la excepción que exige el Art. 26
(I-1813). -/
def tratamientoPermitido (d : TipoDato) (b : Bases) (c : Circunstancias) : Bool :=
  tratamientoLegitimo b && !prohibidoPorElArt26 d c

/-- El contrato y el interés legítimo bastan para un dato común, pero no para uno de salud si no concurre
una circunstancia del Art. 26. -/
theorem sensible_pide_excepcion (d : TipoDato) (b : Bases) (c : Circunstancias)
    (h : prohibidoPorElArt26 d c = true) : tratamientoPermitido d b c = false := by
  simp [tratamientoPermitido, h]

/-- Art. 9, literal a: "Únicamente podrán ser tratados los datos que sean estrictamente necesarios para la
realización de la finalidad." Literal b: "El responsable debe garantizar que el tratamiento sea
transparente para el titular." Los datos van numerados. -/
def interesLegitimoCumpleArt9 (tratados necesarios : List Nat) (transparente : Bool) : Bool :=
  tratados.all necesarios.contains && transparente

/-- Un solo dato de más incumple el Art. 9. -/
theorem un_dato_de_mas_incumple (tratados necesarios : List Nat) (t : Bool) {x : Nat}
    (hx : x ∈ tratados) (hn : x ∉ necesarios) :
    interesLegitimoCumpleArt9 tratados necesarios t = false := by
  have : tratados.all necesarios.contains = false := by
    rw [List.all_eq_false]
    exact ⟨x, hx, by simpa using hn⟩
  simp [interesLegitimoCumpleArt9, this]

end LeyesEcuador.LOPDP
