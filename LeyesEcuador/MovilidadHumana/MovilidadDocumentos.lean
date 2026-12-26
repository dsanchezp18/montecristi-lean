import LeyesEcuador.MovilidadHumana.MovilidadRetornados

/-!
# Pasaportes y documentos de viaje (Ley Orgánica de Movilidad Humana, Arts. 150 a 159)

Autor: Daniel Sánchez

Los cuatro tipos de pasaporte y cuánto valen, a quién se da el de emergencia, cuándo es nulo un pasaporte y cuándo puede
retenerlo la autoridad.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Arts. 150 y 155: tipos y vigencia -/

/-- Art. 150: "Los tipos de pasaportes que confiere el Estado ecuatoriano son: ordinario; diplomático; oficial; y, de
emergencia." -/
inductive TipoDePasaporte where
  | ordinario
  | diplomatico
  | oficial
  | emergencia
  deriving DecidableEq, Repr

/-- Si la vigencia con que se emite cabe en la ley. Art. 155: los pasaportes "ordinario, diplomático y oficial tendrán una
vigencia mínima de diez años"; "El pasaporte de emergencia tendrá una vigencia de hasta tres meses". Tres meses son 90 días
(I-3101). -/
def vigenciaDeEmisionValida (t : TipoDePasaporte) (dias : Nat) : Bool :=
  match t with
  | .emergencia => decide (dias ≤ 90)
  | _ => decide (diasDeAnios 10 ≤ dias)

/-- Si el pasaporte se puede usar hoy. Art. 155: los diplomáticos y oficiales valen "mientras sus portadores desempeñen las
funciones que sustentaron la expedición de tales pasaportes. Concluidas las funciones, dichos pasaportes serán anulados y
desactivados." -/
def pasaporteUtilizable (t : TipoDePasaporte) (dentroDeSuVigencia enFunciones : Bool) : Bool :=
  dentroDeSuVigencia &&
    match t with
    | .diplomatico | .oficial => enFunciones
    | _ => true

/-- Diez años de vigencia no salvan al pasaporte diplomático cuando terminan las funciones. -/
theorem diplomatico_termina_con_el_cargo :
    vigenciaDeEmisionValida .diplomatico 3650 = true ∧ pasaporteUtilizable .diplomatico true false = false ∧
      pasaporteUtilizable .ordinario true false = true := by decide

/-- Ninguna vigencia vale a la vez para un pasaporte ordinario y para uno de emergencia. -/
theorem vigencias_separadas (d : Nat) :
    (vigenciaDeEmisionValida .ordinario d && vigenciaDeEmisionValida .emergencia d) = false := by
  cases h : vigenciaDeEmisionValida .ordinario d && vigenciaDeEmisionValida .emergencia d
  · rfl
  · simp only [vigenciaDeEmisionValida, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [diasDeAnios] at h
    omega

/-- Art. 153, numeral 14: el pasaporte oficial del personal de servicio doméstico contratado por miembros del servicio exterior
vale "hasta quince días posteriores a la conclusión del contrato de trabajo". -/
def pasaporteDeServicioDomesticoVigente (diasDesdeElFinDelContrato : Nat) : Bool :=
  decide (diasDesdeElFinDelContrato ≤ 15)

example : pasaporteDeServicioDomesticoVigente 15 = true ∧ pasaporteDeServicioDomesticoVigente 16 = false := by decide

/-! ## Art. 152: pasaporte diplomático de quien ejerció la Presidencia o Vicepresidencia -/

/-- Cómo terminó el mandato de quien ejerció la Presidencia o Vicepresidencia de la República, y sus condenas. -/
structure Exmandatario where
  destituido : Bool := false
  mandatoRevocado : Bool := false
  /-- Sentencia por alguno de los delitos que enumera el Art. 152, numeral 2. -/
  sentenciadoPorDelitoDeLaLista : Bool := false
  deriving DecidableEq, Repr

/-- Art. 152, numeral 2: lo reciben "Las personas que hayan ejercido la Presidencia o Vicepresidencia de la República". Se niega "a los
mandatarios que hayan sido destituidos del cargo o a quienes les hayan revocado el mandato". Art. 152, numeral 2: "Tampoco se otorgará
pasaporte diplomático a los mandatarios sentenciados por delitos de peculado, cohecho, concusión, enriquecimiento ilícito, delitos
contra la vida, de lesa humanidad, contra la fe pública, de agresión o violencia sexual". -/
def exmandatarioRecibeDiplomatico (m : Exmandatario) : Bool :=
  !(m.destituido || m.mandatoRevocado || m.sentenciadoPorDelitoDeLaLista)

/-- Basta uno de los tres motivos, aunque haya terminado su período. -/
example : exmandatarioRecibeDiplomatico {} = true ∧ exmandatarioRecibeDiplomatico { mandatoRevocado := true } = false ∧
    exmandatarioRecibeDiplomatico { sentenciadoPorDelitoDeLaLista := true } = false := by decide

/-! ## Art. 154: pasaporte de emergencia -/

/-- Quién pide el pasaporte de emergencia. -/
inductive SolicitanteDeEmergencia where
  /-- Persona en situación de movilidad humana que quiere volver al Ecuador o a su lugar de residencia. -/
  | enMovilidad (perdidaORobo necesidadUrgenteComprobada : Bool)
  /-- Persona extranjera residente o con protección internacional sin documentos para regresar al Ecuador. -/
  | residenteOProtegidaSinDocumentos
  /-- Persona extranjera en el país que no puede obtener un documento para salir. -/
  | extranjeraSinDocumentoParaSalir
  deriving DecidableEq, Repr

/-- Lo que puede hacer la autoridad. -/
inductive RespuestaDeEmergencia where
  | loConfiere
  | puedeConferirlo
  | noProcede
  deriving DecidableEq, Repr

/-- Art. 154: se confiere "en caso de pérdida o robo de su pasaporte vigente o necesidad urgente debidamente comprobada". A las
personas extranjeras "también podrá ser entregado", con la identidad validada (I-3129), "sin que esto implique la obligación de otorgar
dicho documento de viaje". -/
def pasaporteDeEmergencia (s : SolicitanteDeEmergencia) (identidadValidada : Bool) : RespuestaDeEmergencia :=
  match s with
  | .enMovilidad perdida urgencia => if perdida || urgencia then .loConfiere else .noProcede
  | .residenteOProtegidaSinDocumentos | .extranjeraSinDocumentoParaSalir =>
    if identidadValidada then .puedeConferirlo else .noProcede

/-- Para la persona extranjera sin documentos el pasaporte de emergencia nunca es una obligación del Estado. -/
theorem extranjera_sin_derecho (v : Bool) :
    pasaporteDeEmergencia .residenteOProtegidaSinDocumentos v ≠ .loConfiere := by
  cases v <;> decide

/-! ## Arts. 157 y 159: nulidad y retención -/

/-- Causas de nulidad del pasaporte. -/
structure DefectosDelPasaporte where
  declaradoFalso : Bool := false
  sinFirmaOSello : Bool := false
  adulteradoODestruido : Bool := false
  otorgadoContraLaLey : Bool := false
  declaradoNulo : Bool := false
  deriving DecidableEq, Repr

/-- Art. 157: es nulo por "Ser declarado falso por la autoridad judicial competente", "No constar la firma o sello de la
autoridad competente", "Tener adulteraciones o estar destruido con la finalidad de modificar su contenido", "No haber sido
otorgado conforme lo dispone esta Ley y su reglamento" o por declaración de autoridad competente. -/
def pasaporteNulo (d : DefectosDelPasaporte) : Bool :=
  d.declaradoFalso || d.sinFirmaOSello || d.adulteradoODestruido || d.otorgadoContraLaLey || d.declaradoNulo

/-- Quién retiene un documento de viaje. -/
inductive QuienRetiene where
  | autoridadMigratoria
  | otraPersona
  deriving DecidableEq, Repr

/-- Art. 159: "Está prohibida la retención de los documentos de viaje de cualquier persona que ingrese, salga o permanezca en el
territorio ecuatoriano, salvo cuando se haya identificado su falsedad o nulidad." Art. 159: la autoridad de movilidad humana o
de control migratorio también puede retenerlos "cuando, existiendo una obligación legal de devolver el pasaporte diplomático,
oficial o documento especial de viaje, la persona no lo haya devuelto". -/
def retencionPermitida (q : QuienRetiene) (falsoONulo debiaDevolverlo : Bool) : Bool :=
  falsoONulo || (q == .autoridadMigratoria && debiaDevolverlo)

/-- Quien contrata a una persona no puede guardarle un pasaporte válido, ni siquiera uno que debía devolverse. -/
theorem empleador_no_retiene (b : Bool) : retencionPermitida .otraPersona false b = false := by
  cases b <;> decide

example : retencionPermitida .autoridadMigratoria (pasaporteNulo { sinFirmaOSello := true }) false = true := by decide

end LeyesEcuador.MovilidadHumana
