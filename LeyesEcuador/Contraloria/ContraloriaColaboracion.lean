import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoTrabajo.PoliticaSalarial
import LeyesEcuador.Contraloria.ContraloriaSanciones
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Colaborar con la Contraloría y defenderse (Ley Orgánica de la Contraloría General del Estado, Arts. 76, 81, 87, 88, 91, 93 y 94)

Autor: Daniel Sánchez

Qué información se debe entregar y en cuánto tiempo, qué pasa con quien la niega, y
con qué abogado se defiende quien tiene una glosa.

El Art. 88 fija una multa de hasta cien salarios mínimos vitales. El Código del
Trabajo mantiene ese salario en US$ 4,00 (Art. 133), así que el tope es de US$ 400
(I-2823).

Lean prueba que ese tope queda por debajo de la multa administrativa más baja de 2026.
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.COGEP

/-! ## Arts. 76 y 88: entregar información -/

/-- Un pedido de información de la Contraloría. -/
structure PedidoDeInformacion where
  hechoPorEscrito : Bool
  paraUnExamenDeAuditoria : Bool
  deriving Repr, DecidableEq

/-- Art. 76: las entidades y servidores deben dar información "exclusivamente para fines del
examen de auditoría", "sobre las operaciones o transacciones cuando les sean requeridas por
escrito". -/
def debeEntregarse (p : PedidoDeInformacion) : Bool :=
  p.hechoPorEscrito && p.paraUnExamenDeAuditoria

/-- Un pedido verbal, o para otro fin, no obliga según este artículo. -/
example : debeEntregarse ⟨false, true⟩ = false ∧ debeEntregarse ⟨true, false⟩ = false := by decide

/-- Art. 88: la información "será proporcionada en un plazo no mayor a diez días, contado desde
la fecha de recepción del requerimiento". Son días de calendario. -/
def informacionEntregadaATiempo (recepcion entrega : Nat) : Bool := enPlazo 10 recepcion entrega

/-- La información se puede entregar el mismo día del pedido y hasta el día 10. -/
example : informacionEntregadaATiempo 5 5 = true ∧ informacionEntregadaATiempo 0 10 = true ∧
    informacionEntregadaATiempo 0 11 = false := by decide

/-! ## Art. 88: quién sanciona al que impide el control -/

/-- Quién actúa sobre el responsable. -/
inductive QuienActua where
  | autoridadNominadora
  | contralor
  deriving Repr, DecidableEq

/-- Art. 88: si un servidor impide el control, "la autoridad nominadora, a petición del Contralor
General, procederá a destituir al responsable y si dicha autoridad no lo hiciere en el plazo de
treinta días, desde la fecha de la solicitud, lo hará el Contralor General". -/
def quienDestituye (diasDesdeLaSolicitud : Nat) (yaLoDestituyeron : Bool) : Option QuienActua :=
  if yaLoDestituyeron then none
  else if diasDesdeLaSolicitud ≤ 30 then some .autoridadNominadora
  else some .contralor

example : quienDestituye 30 false = some .autoridadNominadora ∧
    quienDestituye 31 false = some .contralor ∧ quienDestituye 31 true = none := by decide

/-- El Contralor puede actuar antes por impedir una auditoría que por nepotismo: la LOSEP
(Art. 11) le hace esperar cuarenta y cinco días para separar a quien no podía ser nombrado. -/
theorem actua_antes_que_en_la_losep (d : Nat) (h : LOSEP.separaElContralor d false = true) :
    quienDestituye d false = some .contralor := by
  simp only [LOSEP.separaElContralor, Bool.not_false, Bool.true_and, decide_eq_true_eq] at h
  have : ¬ d ≤ 30 := by omega
  simp [quienDestituye, this]

/-- Art. 88: a las entidades privadas "cuyo capital social está integrado con recursos públicos"
se les impone "una multa de hasta cien salarios mínimos vitales". El salario mínimo vital general
es el del Art. 133 del Código del Trabajo (I-2823). -/
def multaPorImpedirElControlValida (multa : Centavos) : Bool :=
  decide (multa ≤ 100 * CodigoTrabajo.salarioMinimoVitalGeneral)

/-- Art. 88: la multa la impone la autoridad competente a pedido del Contralor, y "si dicha autoridad
no lo hiciere en el plazo de treinta días, desde la fecha de la solicitud, lo hará el Contralor
General". ¿Le toca ya al Contralor? -/
def multaPasaAlContralor (diasDesdeLaSolicitud : Nat) (yaImpuesta : Bool) : Bool :=
  !yaImpuesta && decide (30 < diasDesdeLaSolicitud)

/-- La espera es la misma que para la destitución. -/
theorem misma_espera_para_multar_y_destituir (d : Nat) (ya : Bool) :
    multaPasaAlContralor d ya = true ↔ quienDestituye d ya = some .contralor := by
  cases ya <;> by_cases h : d ≤ 30 <;> simp [multaPasaAlContralor, quienDestituye, h] <;> omega

example : multaPorImpedirElControlValida (usd 400) = true ∧
    multaPorImpedirElControlValida (usd 401) = false := by decide

/-- Ninguna multa del Art. 88 a una entidad privada llega a la multa mínima de 2026 del Art. 46
para un servidor. -/
theorem impedir_el_control_cuesta_menos (m₈₈ m₄₆ : Nat)
    (h : multaPorImpedirElControlValida m₈₈ = true)
    (h' : multaAdministrativaValida 2026 m₄₆ = true) : m₈₈ < m₄₆ := by
  have h1 : m₈₈ ≤ 100 * 400 := of_decide_eq_true h
  have h2 : 1 * 48200 ≤ m₄₆ ∧ m₄₆ ≤ 20 * 48200 := of_decide_eq_true h'
  omega

/-- Lo que hace una persona llamada a declarar o a mostrar documentos. -/
inductive ConductaDelTestigo where
  | declaraConVerdad
  | rehusaComparecerODeclarar
  | declaraEnFalso
  deriving Repr, DecidableEq

/-- Consecuencia para la persona. -/
inductive ConsecuenciaParaElTestigo where
  | ninguna
  | apremioPersonal
  | accionPenal
  deriving Repr, DecidableEq

/-- Art. 88: quien "rehusare comparecer como testigo o rendir declaración o exhibir documentos",
"será compelida por apremio personal". Quien "incurra en falso testimonio" queda sujeta "a las
acciones y penas que establece la ley". -/
def consecuenciaParaElTestigo : ConductaDelTestigo → ConsecuenciaParaElTestigo
  | .declaraConVerdad => .ninguna
  | .rehusaComparecerODeclarar => .apremioPersonal
  | .declaraEnFalso => .accionPenal

/-! ## Art. 81: información de los bancos -/

/-- Art. 81: si el responsable de una institución financiera niega la información, el Contralor
pide la sanción y la Superintendencia "en el término de 15 días de recibida la petición, informará
sobre la sanción impuesta". -/
def superintendenciaInformaATiempo (cal : Calendario) (recepcion informe : Nat) : Bool :=
  enTermino cal 15 recepcion informe

/-- Quince días hábiles son tres semanas: petición el lunes 0, informe hasta el lunes 21. -/
example : superintendenciaInformaATiempo (semanaHabil []) 0 0 = true ∧
    superintendenciaInformaATiempo (semanaHabil []) 0 21 = true ∧
    superintendenciaInformaATiempo (semanaHabil []) 0 22 = false := by decide

/-! ## Art. 87: nombres reservados -/

/-- Quién quiere usar un nombre. -/
inductive UsuarioDelNombre where
  | contraloriaGeneral
  | unidadDeAuditoriaInterna
  | otraUnidadDeEntidadControlada
  deriving Repr, DecidableEq

/-- Art. 87: "ninguna institución sometida a su control podrá crear o mantener unidades
administrativas con la denominación de" Contraloría. -/
def puedeLlamarseContraloria : UsuarioDelNombre → Bool
  | .contraloriaGeneral => true
  | _ => false

/-- Art. 87: los nombres "Auditoría Gubernamental" y "Auditor Gubernamental" "quedarán limitados a
los exámenes efectuados por la Contraloría General del Estado y las unidades de auditoría
interna". -/
def puedeLlamarseAuditoriaGubernamental : UsuarioDelNombre → Bool
  | .otraUnidadDeEntidadControlada => false
  | _ => true

/-- La auditoría interna puede usar uno de los nombres reservados y el otro no. -/
theorem auditoria_interna_un_solo_nombre :
    puedeLlamarseAuditoriaGubernamental .unidadDeAuditoriaInterna = true ∧
      puedeLlamarseContraloria .unidadDeAuditoriaInterna = false := by decide

/-! ## Arts. 91, 93 y 94: discrepar, defenderse y denunciar -/

/-- Art. 91: las opiniones divergentes "serán resueltas, en lo posible, dentro del curso del examen
y de subsistir, constarán en el informe". ¿Debe constar la discrepancia en el informe? -/
def discrepanciaConstaEnElInforme (seResolvioDuranteElExamen : Bool) : Bool :=
  !seResolvioDuranteElExamen

/-- Art. 93: quien tiene una determinación de responsabilidad civil culposa se defiende
"debidamente patrocinados por un Abogado en libre ejercicio profesional, que no tenga relación con
la Contraloría General del Estado". -/
def abogadoPuedePatrocinar (enLibreEjercicio tieneRelacionConLaContraloria : Bool) : Bool :=
  enLibreEjercicio && !tieneRelacionConLaContraloria

example : abogadoPuedePatrocinar true true = false := by decide

/-- Art. 94: "Concédese acción popular para denunciar irregularidades en la administración pública
así como en la Contraloría General del Estado." No hace falta ser el perjudicado. -/
def puedeDenunciar (_esElPerjudicado : Bool) : Bool := true

end LeyesEcuador.Contraloria
