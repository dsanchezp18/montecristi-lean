import LeyesEcuador.CodigoCivil.Personas
import LeyesEcuador.COGEP.Terminos

/-!
# Acceso a los datos y registro de residencia (LOGIDC, Arts. 75, 75.2, 75.3, 75.4 y 96)

Autor: Daniel Sánchez

Quién puede ver los datos del Registro Civil y qué residencia debe registrar cada persona. Los
Arts. 75.1 a 75.7 se agregaron en 2016 (R.O.-S. 790, 5-VII-2016).

El Art. 75.8, que sancionaba no registrar la residencia, se derogó en 2024 (R.O.-S. 517). La
obligación del Art. 75.3 sigue, sin multa en esta ley.
-/

namespace LeyesEcuador.IdentidadCivil

open CodigoCivil

/-! ## Arts. 75 y 96: acceso a los datos -/

/-- Quién pide los datos y con qué título. -/
structure PedidoDeAcceso where
  esElTitular : Bool := false
  autorizadoPorElTitular : Bool := false
  representanteLegal : Bool := false
  ordenJudicial : Bool := false
  /-- Entidad pública o privada que consulta para validar o identificar a una persona. -/
  consultaParaIdentificar : Bool := false
  deriving Repr, DecidableEq

/-- Art. 75: el acceso a los archivos sujetos a confidencialidad "podrá darse únicamente por autorización
de su titular, por el representante legal o por orden judicial." -/
def accesoSegunArt75 (p : PedidoDeAcceso) : Bool :=
  p.esElTitular || p.autorizadoPorElTitular || p.representanteLegal || p.ordenJudicial

/-- Art. 96: la información biométrica y los datos de la cédula, entre ellos domicilio y estado civil,
"podrá ser consultada por entidades externas tanto públicas como privadas para fines de validación o
identificación de las personas." Se lee como excepción al Art. 75 (I-3223). -/
def accesoPermitido (p : PedidoDeAcceso) : Bool :=
  accesoSegunArt75 p || p.consultaParaIdentificar

/-- El Art. 75 dice "únicamente", pero el Art. 96 abre una quinta puerta que no pasa por el titular ni por
un juez. -/
theorem consulta_sin_autorizacion :
    accesoSegunArt75 { consultaParaIdentificar := true } = false ∧
      accesoPermitido { consultaParaIdentificar := true } = true := by decide

/-! ## Art. 75.2: residencia principal y secundaria -/

/-- Un inmueble en relación con una persona. -/
structure Inmueble where
  /-- La persona mora o habita ahí de manera habitual. -/
  moradaHabitual : Bool
  propio : Bool
  /-- Lo dio en arriendo o constituyó sobre él uso, usufructo o habitación. -/
  cedido : Bool := false
  deriving Repr, DecidableEq

inductive ClaseDeResidencia where
  | principal
  | secundaria
  deriving Repr, DecidableEq

/-- `propietarioDeVarios` dice si la persona es dueña de más de un inmueble.

Art. 75.2: residencia es el "lugar habitual de morada o habitación de un individuo,
independientemente del derecho de dominio, uso, usufructo o habitación". Si la persona "es propietaria
de varios bienes inmuebles", registra también los demás como "residencias secundarias", siempre que no
hubiera constituido derechos sobre ellos "ni los hubiera dado en arrendamiento". A quien
tiene un solo inmueble y vive en otro lugar no le alcanza este deber. -/
def claseDeResidencia (propietarioDeVarios : Bool) (i : Inmueble) : Option ClaseDeResidencia :=
  if i.moradaHabitual then some .principal
  else if propietarioDeVarios && i.propio && !i.cedido then some .secundaria
  else none

/-- Vivir en un lugar basta para que sea la residencia principal, sea propio o arrendado. -/
theorem arrendatario_registra_donde_vive (varios propio cedido : Bool) :
    claseDeResidencia varios ⟨true, propio, cedido⟩ = some .principal := rfl

/-- La segunda casa se registra si está libre; arrendada, no. -/
example : claseDeResidencia true ⟨false, true, false⟩ = some .secundaria ∧
    claseDeResidencia true ⟨false, true, true⟩ = none ∧
    claseDeResidencia true ⟨false, false, false⟩ = none := by decide

/-- Quien arrienda donde vive y tiene un solo departamento, vacío, no registra una residencia
secundaria. -/
example : claseDeResidencia false ⟨false, true, false⟩ = none := by decide

/-! ## Art. 75.3: quién debe registrarla -/

/-- Persona que reside en el Ecuador, para el registro de residencia. -/
structure Residente where
  edad : Nat
  /-- Adulta mayor o con discapacidad que no puede hacer el registro por sí misma. -/
  noPuedeRegistrarse : Bool := false
  deriving Repr

/-- Art. 75.3: "Están obligadas al registro todas las personas naturales mayores de edad, nacionales o
extranjeras, que tengan su residencia en territorio ecuatoriano." Quien no puede hacerlo por sí mismo
es registrado por otro. -/
def seRegistraPorSiMisma (r : Residente) : Bool := esMayorDeEdad r.edad && !r.noPuedeRegistrarse

/-- Art. 75.3: quien está obligado y mora "con niños, niñas, adolescentes, personas adultas mayores que no
puedan realizar el registro por sí mismas, o personas con discapacidad que no puedan ejercer esta
obligación de manera personal", las registra "en el mismo acto." -/
def laRegistraOtraPersona (r : Residente) : Bool := esMenorDeEdad r.edad || r.noPuedeRegistrarse

/-- Entre las dos reglas no queda nadie fuera, y nadie está en las dos. -/
theorem residencia_cubre_a_todos (r : Residente) :
    laRegistraOtraPersona r = !seRegistraPorSiMisma r := by
  simp [laRegistraOtraPersona, seRegistraPorSiMisma, esMenorDeEdad]

/-- Art. 75.3: si el Registro Civil presume falsedad en los datos, "en el plazo de 30 días, pondrá en
conocimiento mediante denuncia a la autoridad competente." Se cuenta desde que la presume
(I-3224). -/
def denunciaPorFalsedadATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-! ## Art. 75.4: plazo para actualizar -/

/-- Art. 75.4: la residencia se registra o actualiza "hasta un plazo máximo de treinta días hábiles
posteriores a la fecha en la que se modificó la residencia." Son los días hábiles del COGEP. Solo fija
hasta cuándo: actualizar el mismo día del cambio también es a tiempo. -/
def residenciaActualizadaATiempo (cal : COGEP.Calendario) (cambio actualizacion : Nat) : Bool :=
  COGEP.enTermino cal 30 cambio actualizacion

/-- Treinta días hábiles nunca son menos que treinta corridos: quien actualiza dentro del mes siempre está
a tiempo, haya o no feriados. -/
theorem dentro_de_treinta_corridos (cal : COGEP.Calendario) (c a : Nat)
    (h : COGEP.enPlazo 30 c a = true) : residenciaActualizadaATiempo cal c a = true :=
  COGEP.plazo_dentro_de_termino cal h

/-- Quien se mudó un lunes (día 0), sin feriados de por medio, tiene hasta el lunes de la séptima semana:
42 días corridos. -/
example : residenciaActualizadaATiempo (COGEP.semanaHabil []) 0 42 = true ∧
    residenciaActualizadaATiempo (COGEP.semanaHabil []) 0 43 = false := by decide

example : residenciaActualizadaATiempo (COGEP.semanaHabil []) 0 0 = true := by decide

/-- Cada feriado entre semana lo alarga un día. -/
example : residenciaActualizadaATiempo (COGEP.semanaHabil [10]) 0 43 = true := by decide

end LeyesEcuador.IdentidadCivil
