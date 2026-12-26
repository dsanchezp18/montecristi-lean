import LeyesEcuador.Constitucion.Nacionalidad
import LeyesEcuador.MovilidadHumana.MovilidadResidencia

/-!
# Naturalización (Ley Orgánica de Movilidad Humana, Arts. 71 a 77A)

Autor: Daniel Sánchez

Las cinco vías para adquirir la nacionalidad ecuatoriana que prevé la Constitución y lo que la ley pide en
cada una: años de residencia, requisitos de la carta y sus exenciones, matrimonio o unión de hecho,
adopción, hijas e hijos de personas naturalizadas y servicios relevantes.

La concesión de la carta es discrecional (Art. 77): cumplir los requisitos permite pedirla, no la asegura.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

open Constitucion

/-! ## Art. 71: tiempo de residencia para pedir la carta -/

/-- Situación de quien pide la carta. -/
inductive SituacionParaCarta where
  | residentePermanente
  | refugiadaOApatrida
  | otra
  deriving DecidableEq, Repr

/-- Art. 71: pueden pedir la carta quienes "ostenten visa de residencia permanente y se encuentren domiciliadas
en el Ecuador de forma regular al menos por tres años, a la fecha de ingreso de la solicitud", y "Las personas
reconocidas por el Estado ecuatoriano como refugiadas y apátridas que hayan permanecido en el país al menos por
dos años". Los tres años son de domicilio regular: cuenta también el tiempo de residencia temporal
(I-3110). Los dos años son de permanencia en el país, aunque empiecen antes del reconocimiento. `dias` cuenta una cosa o la
otra según la situación. -/
def tiempoParaCarta (s : SituacionParaCarta) (dias : Nat) : Bool :=
  match s with
  | .residentePermanente => decide (diasDeAnios 3 ≤ dias)
  | .refugiadaOApatrida => decide (diasDeAnios 2 ≤ dias)
  | .otra => false

/-- La persona refugiada o apátrida puede pedirla un año antes. -/
theorem refugiada_un_anio_antes (d : Nat) :
    tiempoParaCarta .refugiadaOApatrida d = tiempoParaCarta .residentePermanente (d + 365) := by
  simp only [tiempoParaCarta, diasDeAnios]
  congr 1
  apply propext
  omega

example : tiempoParaCarta .residentePermanente 1095 = true ∧
    tiempoParaCarta .residentePermanente 1094 = false ∧ tiempoParaCarta .otra 5000 = false := by decide

/-! ## Art. 72: requisitos de la carta -/

/-- Lo que se comprueba de quien pide la carta. -/
structure SolicitudDeCarta where
  situacion : SituacionParaCarta
  /-- Años cumplidos a la fecha de la solicitud. -/
  edad : Nat
  residenciaRegularYContinua : Bool := true
  documentoDeNacimiento : Bool := true
  /-- Consentimiento de quien tiene la patria potestad o la tutela, si es menor. -/
  consentimiento : Bool := false
  conoceElEcuador : Bool := true
  hablaCastellano : Bool := true
  mediosPropios : Bool := true
  mediosDeQuienAmpara : Bool := false
  alDiaConElEstado : Bool := true
  entrevista : Bool := true
  /-- Terminó en el Ecuador una carrera o un posgrado dictado en castellano. -/
  estudiosSuperioresEnCastellano : Bool := false
  tieneDiscapacidad : Bool := false
  /-- Discapacidad intelectual que priva del uso de la razón, o que hace imposible cumplir los requisitos. -/
  discapacidadQueExime : Bool := false
  deriving DecidableEq, Repr

/-- Numerales 5, 6 y 9 del Art. 72: los que admiten exención. -/
inductive PruebaDeCarta where
  | conocimientos
  | castellano
  | entrevista
  deriving DecidableEq, Repr

/-- Quién está exento de cada prueba.

Art. 72: "Se exceptúan del cumplimiento de los requisitos establecidos en los numerales 5 y 6 de este artículo
quienes comprueben haber cursado y finalizado una carrera universitaria" o un posgrado en el Ecuador, si se
dictaron en castellano.

Art. 72: "Quienes tuvieren más de 65 años de edad en la fecha en la que ingresen la solicitud" están exentos del
numeral 5, "pero deberán hablar y escribir en idioma castellano". "Más de 65" se lee como 65 años cumplidos
(I-3111).

Art. 72: "Quedan exonerados de los requisitos establecidos en los numerales 5 y 9 de este artículo, las niñas,
niños y adolescentes" y las personas con las discapacidades que describe. -/
def exenta (s : SolicitudDeCarta) : PruebaDeCarta → Bool
  | .conocimientos =>
    s.estudiosSuperioresEnCastellano || decide (65 ≤ s.edad) || decide (s.edad < 18) || s.discapacidadQueExime
  | .castellano => s.estudiosSuperioresEnCastellano
  | .entrevista => decide (s.edad < 18) || s.discapacidadQueExime

/-- Si se cumplen los nueve requisitos del Art. 72.

Art. 72, numeral 1: "Residir de forma regular y continua en el país con una visa de residencia permanente". Para
las personas refugiadas y apátridas no se exige la visa permanente, porque el Art. 71 les abre la carta sin
pedirla (I-3112). El numeral 2 las exime del documento de nacimiento apostillado: "excepto en el caso de aquellas
personas reconocidas por el Ecuador como refugiados y/o apátridas".

Art. 72, numeral 3: "Tener más de 18 años de edad cumplidos a la fecha de la solicitud". Numeral 4: "Para las
personas menores de 18 años de edad se requerirá el consentimiento de quienes tengan la patria potestad o tutela
legal". Los dos numerales son alternativos y quien cumplió 18 entra en el primero (I-3111).

Art. 72, numeral 7: si la persona es menor de edad o tiene discapacidad y depende de un tercero, "la persona en
quien se amparan podrá acreditar los medios de vida necesarios para la subsistencia de los amparados". -/
def cumpleRequisitosDeCarta (s : SolicitudDeCarta) : Bool :=
  s.residenciaRegularYContinua &&
    (s.documentoDeNacimiento || s.situacion == .refugiadaOApatrida) &&
    (decide (18 ≤ s.edad) || s.consentimiento) &&
    (s.conoceElEcuador || exenta s .conocimientos) &&
    (s.hablaCastellano || exenta s .castellano) &&
    (s.mediosPropios || ((decide (s.edad < 18) || s.tieneDiscapacidad) && s.mediosDeQuienAmpara)) &&
    s.alDiaConElEstado && (s.entrevista || exenta s .entrevista)

/-- Art. 71 y Art. 72 juntos: tiempo y requisitos. -/
def puedePedirCarta (s : SolicitudDeCarta) (dias : Nat) : Bool :=
  tiempoParaCarta s.situacion dias && cumpleRequisitosDeCarta s

/-- El castellano solo lo exime el estudio superior dictado en castellano: ni la edad ni la discapacidad. -/
theorem castellano_solo_por_estudios (s : SolicitudDeCarta) (h : s.estudiosSuperioresEnCastellano = false)
    (hc : s.hablaCastellano = false) (d : Nat) : puedePedirCarta s d = false := by
  simp [puedePedirCarta, cumpleRequisitosDeCarta, exenta, h, hc]

/-- Quien cumplió 65 no rinde la prueba de conocimientos, pero sí la entrevista. -/
example : cumpleRequisitosDeCarta
      { situacion := .residentePermanente, edad := 65, conoceElEcuador := false } = true ∧
    cumpleRequisitosDeCarta
      { situacion := .residentePermanente, edad := 64, conoceElEcuador := false } = false ∧
    cumpleRequisitosDeCarta
      { situacion := .residentePermanente, edad := 65, entrevista := false } = false := by decide

/-! ## Arts. 73 y 73A: matrimonio o unión de hecho -/

/-- Dónde y cómo se formó la unión con una persona ecuatoriana. -/
inductive UnionConEcuatoriana where
  | matrimonioEnEcuador
  | matrimonioEnElExterior
  | unionDeHecho
  deriving DecidableEq, Repr

/-- Días que corren desde la fecha que la ley cuenta en cada caso.

Art. 73, numeral 1: matrimonio en el Ecuador, "luego de transcurridos 2 años desde la fecha de su celebración".
Numeral 2: matrimonio en el exterior, "luego de transcurridos 2 años desde la fecha de inscripción" en el
Registro Civil. Numeral 3: unión de hecho, "luego de transcurridos 2 años contados a partir de la fecha de
inscripción de la misma". -/
def diasQueCuentan (u : UnionConEcuatoriana) (desdeCelebracion desdeInscripcion : Nat) : Nat :=
  match u with
  | .matrimonioEnEcuador => desdeCelebracion
  | _ => desdeInscripcion

/-- Requisitos del Art. 73A, además del tiempo. -/
structure SolicitudPorUnion where
  union : UnionConEcuatoriana
  diasDesdeCelebracion : Nat
  diasDesdeInscripcion : Nat
  domicilioEnEcuador : Bool := true
  /-- Residencia vigente al presentar la solicitud y durante el proceso. -/
  residenciaVigente : Bool := true
  esVisitanteOSolicitante : Bool := false
  documentoDeNacimiento : Bool := true
  actaInscrita : Bool := true
  entrevista : Bool := true
  alDiaConElEstado : Bool := true
  mediosDeVida : Bool := true
  deriving DecidableEq, Repr

/-- Art. 73: hace falta el tiempo y "siempre que el domicilio se encuentre establecido en el país". Art. 73A: la
residencia puede ser "en cualquiera de las categorías migratorias señaladas en esta Ley, a excepción de las
categorías de visitante temporal y solicitante de protección internacional". Basta entonces una residencia
temporal. -/
def puedePedirPorUnion (s : SolicitudPorUnion) : Bool :=
  decide (diasDeAnios 2 ≤ diasQueCuentan s.union s.diasDesdeCelebracion s.diasDesdeInscripcion) &&
    s.domicilioEnEcuador && s.residenciaVigente && !s.esVisitanteOSolicitante && s.documentoDeNacimiento &&
    s.actaInscrita && s.entrevista && s.alDiaConElEstado && s.mediosDeVida

/-- Quien se casó en el exterior hace cinco años e inscribió el matrimonio hace uno todavía no puede pedirla; con
las mismas fechas, si se casó en el Ecuador, sí. -/
theorem inscripcion_tardia :
    puedePedirPorUnion ⟨.matrimonioEnElExterior, 1825, 365, true, true, false, true, true, true, true, true⟩ =
        false ∧
      puedePedirPorUnion ⟨.matrimonioEnEcuador, 1825, 365, true, true, false, true, true, true, true, true⟩ =
        true := by decide

/-- Art. 73: "El procedimiento administrativo, en ningún caso, podrá exceder de noventa días contados a partir de
la fecha de presentación de la solicitud." Días de calendario. -/
def tramitePorUnionATiempo (dias : Nat) : Bool := decide (dias ≤ 90)

/-! ## Art. 76: servicios relevantes -/

/-- Art. 76: la persona "que haya permanecido de forma regular por más de 3 años en el territorio ecuatoriano y
haya prestado servicios relevantes al país podrá adquirir la nacionalidad por naturalización". La otorga la
Presidencia de la República. -/
def puedePorServicios (diasRegulares : Nat) (serviciosRelevantes otorgadaPorPresidencia : Bool) : Bool :=
  decide (diasDeAnios 3 < diasRegulares) && serviciosRelevantes && otorgadaPorPresidencia

/-- La vía de los servicios relevantes no es más corta que la carta: el día en que se cumplen tres años ya se puede
pedir la carta y todavía no la otra. -/
theorem servicios_no_acorta (d : Nat) (s o : Bool) (h : puedePorServicios d s o = true) :
    tiempoParaCarta .residentePermanente d = true := by
  simp only [puedePorServicios, tiempoParaCarta, Bool.and_eq_true, decide_eq_true_eq] at *
  exact Nat.le_of_lt h.1.1

example : puedePorServicios 1095 true true = false ∧ puedePorServicios 1096 true true = true := by decide

/-! ## Las cinco vías y el Art. 8 de la Constitución -/

inductive ViaDeNaturalizacion where
  /-- Arts. 71 y 72. -/
  | carta
  /-- Art. 73. -/
  | matrimonioOUnion
  /-- Art. 74. -/
  | adopcion
  /-- Art. 75. -/
  | hijaDeNaturalizado
  /-- Art. 76. -/
  | serviciosRelevantes
  deriving DecidableEq, Repr

/-- La persona naturalizada por cada vía, con los datos del Art. 8 de la Constitución.

Art. 74: "La persona ecuatoriana que adopte niños, niñas y adolescentes extranjeros podrá solicitar el registro
de la nacionalidad por naturalización de los mismos". Art. 75: las hijas e hijos nacidos en el exterior de madre
o padre naturalizados "conservarán la nacionalidad ecuatoriana si no expresan voluntad contraria". -/
def personaNaturalizada (v : ViaDeNaturalizacion) (edad : Nat) : Persona :=
  match v with
  | .carta => { edad, cartaNaturalizacion := true }
  | .matrimonioOUnion => { edad, matrimonioConformeLey := true }
  | .adopcion => { edad, adoptadaMenor := true }
  | .hijaDeNaturalizado => { edad, hijaDeNaturalizado := true }
  | .serviciosRelevantes => { edad, serviciosRelevantes := true }

/-- Toda vía de la ley da la nacionalidad según la Constitución, a cualquier edad y sin voluntad contraria. -/
theorem vias_como_constitucion (v : ViaDeNaturalizacion) (edad : Nat) :
    ecuatoriano (personaNaturalizada v edad) = true := by
  cases v <;> simp [personaNaturalizada, ecuatoriano, porNaturalizacion]

/-! ## Arts. 77 y 77A: desde cuándo -/

/-- Art. 77: la nacionalidad se adquiere "desde el día en que la autoridad de movilidad humana emite el acto
administrativo que acredita tal condición y el beneficiario presente el comprobante de pago correspondiente".
Hacen falta las dos cosas, así que cuenta la última (I-3113). -/
def diaDeAdquisicion (diaDelActo diaDelComprobante : Nat) : Nat := max diaDelActo diaDelComprobante

/-- Art. 77A: la cédula de ciudadanía debe obtenerse "en un plazo no mayor de 45 días contados a partir de la fecha
de entrega de la resolución de naturalización". -/
def cedulaATiempo (diasDesdeLaEntrega : Nat) : Bool := decide (diasDesdeLaEntrega ≤ 45)

example : diaDeAdquisicion 10 25 = 25 ∧ cedulaATiempo 45 = true ∧ cedulaATiempo 46 = false := by decide

end LeyesEcuador.MovilidadHumana
