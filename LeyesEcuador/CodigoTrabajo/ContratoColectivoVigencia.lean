import LeyesEcuador.CodigoTrabajo.ContratoColectivo
import LeyesEcuador.CodigoTrabajo.CausasTerminacion

/-!
# Contrato colectivo: duración, revisión, terminación y contrato obligatorio (Código del Trabajo, Arts. 239, 248 a 261, con el 251 y el 256)

Autor: Daniel Sánchez

Las tres duraciones posibles, cuándo se puede revisar un colectivo y con qué
mayoría, qué causas lo terminan (las del Art. 169 que el Art. 250 toma) y el
contrato colectivo obligatorio: las dos terceras partes que lo exigen, la
oposición de quince días, el plazo de dos años con su prórroga y su fin.

Los meses y los años se cuentan completos: un año tiene 365 días (I-02) y los
plazos "de N días" van hasta el día N inclusive (I-95). Las lecturas que el
texto no fija son I-142, I-146, I-147 y I-148 en `docs/interpretaciones.md`.

Sin regla que se pueda calcular: el Art. 249 (el empleador que no acepta la
reforma se separa y contrata con sus trabajadores), y el Art. 261 (acción de daños y perjuicios).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 239: duración -/

/-- Art. 239: "El contrato colectivo puede celebrarse:" "Por tiempo
indefinido;", "Por tiempo fijo; y,", "Por el tiempo de duración de una empresa
o de una obra determinada." -/
inductive DuracionDelColectivo where
  | indefinida
  /-- Por tiempo fijo, en días. -/
  | fija (dias : Nat)
  | porEmpresaOObra
  deriving Repr, DecidableEq

/-- Plazo convenido, si lo hay. Solo el tiempo fijo tiene plazo, en días
(I-142). -/
def plazoConvenido : DuracionDelColectivo → Option Nat
  | .fija d => some d
  | _ => none

/-! ## Art. 248: revisión -/

/-- Art. 248: "Todo contrato colectivo es revisable total o parcialmente al
finalizar el plazo convenido y, en caso de no haberlo, cada dos años". Día de
la próxima revisión, contado desde el día del contrato o de la última
revisión. -/
def diaDeLaProximaRevision (diaDeReferencia : Nat) (d : DuracionDelColectivo) : Nat :=
  match plazoConvenido d with
  | some p => diaDeReferencia + p
  | none => diaDeReferencia + 2 * 365

example : diaDeLaProximaRevision 0 (.fija 1000) = 1000 := by decide

example : diaDeLaProximaRevision 0 .indefinida = 730 := by decide

/-- Art. 248: "Pedida por la asociación de trabajadores, la revisión se hará
siempre que ella represente más del cincuenta por ciento de la totalidad de
los trabajadores a quienes afecte el contrato. Pedida por los empleadores, se
efectuará siempre que los proponentes tengan a su servicio más del cincuenta
por ciento de la totalidad de los trabajadores a quienes se refiera el
contrato." En ambos casos, quien pide debe representar más de la mitad de los
trabajadores a quienes afecta. -/
def solicitudDeRevisionProcede (trabajadoresDelProponente totalDeAfectados : Nat) : Bool :=
  mayoriaAbsoluta trabajadoresDelProponente totalDeAfectados

/-- Art. 248: "La solicitud de revisión se presentará, por escrito, ante la
autoridad que legalizó el contrato, sesenta días, por lo menos, antes de
vencerse el plazo". -/
def solicitudDeRevisionEnTiempo (diasAntesDelVencimiento : Nat) : Bool :=
  60 ≤ diasAntesDelVencimiento

/-- Con exactamente sesenta días de anticipación la solicitud llega a tiempo;
con cincuenta y nueve, no. -/
example : solicitudDeRevisionEnTiempo 60 = true := by decide

example : solicitudDeRevisionEnTiempo 59 = false := by decide

/-- Art. 248: "Hasta que se resuelva lo conveniente, quedará en vigor el
contrato cuya revisión se pida." -/
def rigeElContratoAnterior (revisionResuelta : Bool) : Bool := !revisionResuelta

/-- Art. 248, último inciso: la revisión se hace constar por escrito "no siendo
aplicable lo señalado en el artículo 233 de este Código en la parte relativa a
las indemnizaciones, siempre y cuando en el contrato colectivo materia de la
revisión estipule indemnizaciones superiores." Si el colectivo estipula más de
doce meses de remuneración, rige lo estipulado; si no, la indemnización del
Art. 233 (I-146). -/
def indemnizacionPorDespidoEnRevision (estipuladaEnElColectivo : Option Centavos)
    (remuneracion : Centavos) : Centavos :=
  match estipuladaEnElColectivo with
  | some e => if indemnizacionPorDespidoEnNegociacion remuneracion < e then e
      else indemnizacionPorDespidoEnNegociacion remuneracion
  | none => indemnizacionPorDespidoEnNegociacion remuneracion

/-- En revisión, la indemnización nunca baja de la del Art. 233. -/
theorem revision_no_baja_del_art233 (e : Option Centavos) (r : Centavos) :
    indemnizacionPorDespidoEnNegociacion r ≤ indemnizacionPorDespidoEnRevision e r := by
  unfold indemnizacionPorDespidoEnRevision
  cases e with
  | none => exact Nat.le_refl _
  | some x =>
    simp only
    split
    · exact Nat.le_of_lt ‹_›
    · exact Nat.le_refl _

/-- Si lo estipulado es superior, rige lo estipulado. -/
theorem revision_rige_lo_estipulado (e r : Centavos)
    (h : indemnizacionPorDespidoEnNegociacion r < e) :
    indemnizacionPorDespidoEnRevision (some e) r = e := by
  simp [indemnizacionPorDespidoEnRevision, h]

/-! ## Art. 250: terminación -/

/-- Art. 250: "Los contratos o pactos colectivos terminan por las causas
fijadas en los numerales 1, 2, 3, 4 y 6 del artículo 169 de este Código." Las
cinco causas del Art. 169 que aplican (la formalización del Art. 169 está en
`CausasTerminacion.lean`). -/
def terminaElColectivoPorCausa : CausaTerminacion → Bool
  | .previstaEnElContrato => true
  | .acuerdoDeLasPartes => true
  | .conclusionDeLaObra => true
  | .muerteOIncapacidadDelEmpleador => true
  | .casoFortuitoOFuerzaMayor => true
  | _ => false

/-- Las nueve causas del Art. 169. -/
def todasLasCausasDelArt169 : List CausaTerminacion :=
  [.previstaEnElContrato, .acuerdoDeLasPartes, .conclusionDeLaObra,
    .muerteOIncapacidadDelEmpleador, .muerteOIncapacidadDelTrabajador,
    .casoFortuitoOFuerzaMayor, .voluntadDelEmpleador, .voluntadDelTrabajador,
    .desahucioDelTrabajador]

/-- De las nueve causas del Art. 169, cinco terminan el colectivo. -/
theorem cinco_causas_terminan_el_colectivo :
    (todasLasCausasDelArt169.filter terminaElColectivoPorCausa).length = 5 := by decide

/-- Art. 250: "También terminan por disolución o extinción de la asociación
contratante, cuando no se constituyese otra que tome a su cargo el contrato
celebrado por la anterior." -/
def terminaElColectivoPorDisolucion (asociacionDisuelta otraAsumeElContrato : Bool) : Bool :=
  asociacionDisuelta && !otraAsumeElContrato

/-- La disolución no termina el colectivo si otra asociación lo asume. -/
theorem disolucion_con_sucesora_no_termina (d : Bool) :
    terminaElColectivoPorDisolucion d true = false := by
  simp [terminaElColectivoPorDisolucion]

/-! ## Arts. 252 a 255: contrato colectivo obligatorio -/

/-- Art. 252: el contrato "celebrado por las dos terceras partes tanto de
empleadores como de trabajadores organizados dentro de una misma rama de la
industria y en determinada provincia, será obligatorio para todos los
empleadores y trabajadores de la industria y provincia de que se trate, si así
se resolviere por Decreto Ejecutivo". Se exigen las dos terceras partes de los
empleadores y las de los trabajadores. -/
def alcanzaLaMayoriaDeDosTercios (empleadoresFirmantes empleadoresTotal trabajadoresFirmantes
    trabajadoresTotal : Nat) : Bool :=
  alMenos 2 3 empleadoresFirmantes empleadoresTotal &&
    alMenos 2 3 trabajadoresFirmantes trabajadoresTotal

/-- Art. 253: "Los empleadores o los trabajadores, cuando se hallaren en el caso
del artículo anterior, podrán pedir que un contrato colectivo sea declarado
obligatorio". Solo pueden pedirlo quienes reúnen la mayoría del Art. 252. -/
def puedePedirseLaObligatoriedad : Nat → Nat → Nat → Nat → Bool := alcanzaLaMayoriaDeDosTercios

/-- Con 70 de 100 empleadores y 60 de 90 trabajadores, hay mayoría; con 66 de
100 empleadores, no. -/
example : alcanzaLaMayoriaDeDosTercios 70 100 60 90 = true := by decide

example : alcanzaLaMayoriaDeDosTercios 66 100 60 90 = false := by decide

/-- Art. 253: la solicitud se publica "por carteles fijados durante tres días"
cuando no hay periódico en la provincia. -/
def diasDeCartelesSinPeriodico : Nat := 3

/-- Art. 254: "Dentro de los quince días siguientes a la publicación de la
solicitud, cualquier empresario, trabajador o grupo de empresarios o de
trabajadores pertenecientes a la misma industria en la provincia de que se
trate, podrán presentar oposición motivada". -/
def oposicionEnPlazo (diasDesdeLaPublicacion : Nat) : Bool := diasDesdeLaPublicacion ≤ 15

/-- Art. 255: "Transcurrido el término de quince días sin haberse presentado
oposición, el contrato colectivo, mediante decreto ejecutivo, será declarado
obligatorio". -/
def seDeclaraObligatorio (diasDesdeLaPublicacion : Nat) (hayOposicion : Bool) : Bool :=
  decide (15 < diasDesdeLaPublicacion) && !hayOposicion

/-- Los Arts. 254 y 255 no dejan hueco ni se pisan: pasados los quince días ya
no cabe oposición, y dentro de ellos no se declara. -/
theorem oposicion_o_declaratoria (d : Nat) (o : Bool) :
    (oposicionEnPlazo d = true ∨ seDeclaraObligatorio d o = true ∨ o = true) ∧
      ¬ (oposicionEnPlazo d = true ∧ seDeclaraObligatorio d o = true) := by
  simp only [oposicionEnPlazo, seDeclaraObligatorio, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · by_cases h : d ≤ 15
    · exact Or.inl h
    · cases o <;> simp_all
  · intro ⟨h1, h2, _⟩
    omega

/-! ## Arts. 257 a 260: efectos, plazo, revisión y fin -/

/-- Art. 257: el contrato obligatorio "se aplicará no obstante cualquier
estipulación en contrario, contenida en los contratos individuales o
colectivos que la empresa tenga celebrados, salvo en aquellos puntos en que las
estipulaciones sean más favorables al trabajador." Para una cantidad en que más
es mejor para el trabajador, rige la mayor, como en el Art. 4. -/
def condicionConContratoObligatorio (estipulada delObligatorio : Centavos) : Centavos :=
  valorEfectivo estipulada delObligatorio

/-- El contrato obligatorio fija un mínimo. -/
theorem obligatorio_es_minimo (e o : Centavos) :
    o ≤ condicionConContratoObligatorio e o :=
  minimo_le_valorEfectivo e o

/-- Lo más favorable estipulado se conserva. -/
theorem favorable_se_conserva (e o : Nat) (h : o ≤ e) :
    condicionConContratoObligatorio e o = e := by
  simp [condicionConContratoObligatorio, valorEfectivo, Nat.not_lt.mpr h]

/-- Art. 258: "El Presidente de la República fijará el plazo de vigencia del
contrato obligatorio, que no excederá de dos años." Plazo en meses. -/
def plazoDelObligatorioValido (meses : Nat) : Bool := meses ≤ 24

/-- Art. 258: "El plazo así señalado se entenderá prorrogado por igual tiempo si
antes de tres meses de su expiración, la mayoría de empleadores o
trabajadores, computada según el artículo 252, no expresare su voluntad de dar
por terminado el contrato." La mayoría "computada según el artículo 252" es la
de dos terceras partes, de empleadores o de trabajadores (I-147).

`empleadoresQueTerminan` y `trabajadoresQueTerminan` cuentan solo a quienes
expresaron su voluntad antes de los tres últimos meses del plazo: una
manifestación posterior no impide la prórroga. -/
def seProrrogaElObligatorio (empleadoresQueTerminan empleadoresTotal trabajadoresQueTerminan
    trabajadoresTotal : Nat) : Bool :=
  !(alMenos 2 3 empleadoresQueTerminan empleadoresTotal ||
      alMenos 2 3 trabajadoresQueTerminan trabajadoresTotal)

/-- Si nadie manifiesta su voluntad de terminar, el contrato se prorroga. -/
theorem sin_manifestaciones_se_prorroga (e t : Nat) (he : 0 < e) (ht : 0 < t) :
    seProrrogaElObligatorio 0 e 0 t = true := by
  simp only [seProrrogaElObligatorio, alMenos]
  simp
  omega

/-- Art. 259: la revisión procede, "siempre que existan condiciones económicas
que lo justifiquen", "a solicitud de empleadores y trabajadores que
representen las dos terceras partes a las que se refiere el artículo 252 de
este Código." -/
def revisionDelObligatorioProcede (hayCondicionesEconomicas : Bool)
    (empleadoresSolicitantes empleadoresTotal trabajadoresSolicitantes trabajadoresTotal : Nat) :
    Bool :=
  hayCondicionesEconomicas &&
    alcanzaLaMayoriaDeDosTercios empleadoresSolicitantes empleadoresTotal trabajadoresSolicitantes
      trabajadoresTotal

/-- Art. 260: "La falta de nuevo acuerdo de esa mayoría pone fin a la vigencia
del contrato colectivo obligatorio". -/
def terminaElObligatorio (hayNuevoAcuerdoDeLaMayoria : Bool) : Bool := !hayNuevoAcuerdoDeLaMayoria

/-! ## Art. 251: efectos del incumplimiento -/

/-- Lo que puede hacer la parte cumplida cuando la otra incumple. -/
inductive RemedioColectivo where
  | loConvenido
  | terminarConPerjuicios
  | exigirCumplimientoConPerjuicios
  deriving DecidableEq, Repr

/-- Art. 251: "En caso de incumplimiento de alguna o algunas de las condiciones del contrato colectivo por una de las partes, se estará a lo expresamente convenido." Y: "la parte que no hubiere dado motivo al incumplimiento podrá optar entre dar por terminado el contrato o exigir su cumplimiento con indemnización". -/
def remediosDelContratoColectivo (hayPacto : Bool) : List RemedioColectivo :=
  if hayPacto then [.loConvenido]
  else [.terminarConPerjuicios, .exigirCumplimientoConPerjuicios]

/-- Art. 251: sin pacto, la parte cumplida tiene dos caminos. -/
example : (remediosDelContratoColectivo false).length = 2 := by decide

/-! ## Art. 256: oposición a la declaratoria de obligatoriedad -/

/-- Art. 256: "Si la oposición resultare desprovista de fundamento, el Presidente de la República expedirá el correspondiente decreto declarando obligatorio el contrato colectivo." Si tiene fundamento el texto no dice qué pasa, y el modelo no responde (I-148). -/
def seDeclaraObligatorioTrasOposicion (sinFundamento : Bool) : Option Bool :=
  if sinFundamento then some true else none

end LeyesEcuador.CodigoTrabajo
