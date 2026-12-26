import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.CodigoTributario.Coactiva
import LeyesEcuador.CodigoTributario.CTribEjecucionRemate
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion

/-!
# Tercerías, excepciones e insolvencia (Código Orgánico Administrativo, Arts. 322 a 329)

Autor: Daniel Sánchez

Cómo se defiende una persona frente al cobro coactivo: quien dice ser dueña de lo embargado, con una
tercería excluyente; otra acreedora, con una coadyuvante; y quien debe, con una demanda de
excepciones que solo admite ocho motivos.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 322 a 326: insolvencia y tercerías -/

/-- Art. 322: se promueve la insolvencia o quiebra "en caso de que los bienes embargados o el
producto de los procedimientos de remate no permitan solucionar íntegramente la deuda". -/
def promueveInsolvencia (deuda recuperado : Nat) : Bool := decide (recuperado < deuda)

/-- Art. 323: las coadyuvantes intervienen "desde que se haya ordenado el embargo de bienes hasta
antes del remate, acompañando el título en que se funde su acreencia". Los días se numeran. -/
def coadyuvanteOportuna (ordenDeEmbargo presentacion remate : Nat) (acompanaTitulo : Bool) : Bool :=
  decide (ordenDeEmbargo ≤ presentacion) && decide (presentacion < remate) && acompanaTitulo

/-- Art. 323: su crédito se paga "con el sobrante del producto del remate". Lo que cobra quien
interviene como tercera. -/
def cobroDelCoadyuvante (producto deudaCoactiva creditoDelTercero : Nat) : Nat :=
  min creditoDelTercero (producto - deudaCoactiva)

/-- Si el remate no cubre la deuda con la administración, la tercera no cobra nada. -/
theorem sin_sobrante_no_cobra (p d c : Nat) (h : p ≤ d) : cobroDelCoadyuvante p d c = 0 := by
  simp only [cobroDelCoadyuvante]
  omega

/-- Cómo se presenta una tercería excluyente. -/
inductive TerceriaExcluyente where
  | conTitulo
  /-- Con juramento de presentar el título en estos días. -/
  | conProtesta (dias : Nat)
  deriving Repr, DecidableEq

/-- Art. 324: se propone "presentando título que justifique la propiedad o protestando, con
juramento, hacerlo en un término no menor de diez días ni mayor de treinta". -/
def terceriaAdmisible : TerceriaExcluyente → Bool
  | .conTitulo => true
  | .conProtesta dias => decide (10 ≤ dias) && decide (dias ≤ 30)

/-- El margen de diez a treinta días es el del Código Tributario. -/
theorem protesta_como_en_tributos (d : Nat) :
    terceriaAdmisible (.conProtesta d) = CodigoTributario.plazoDeTerceriaValido d := rfl

/-- Efecto de la tercería excluyente sobre el cobro. -/
inductive EfectoDeLaTerceriaExcluyente where
  | suspende
  /-- El ejecutor cancela ese embargo y sigue con otros bienes. -/
  | sigueConOtrosBienes
  /-- El cobro sigue, pero un remate no se puede adjudicar hasta tramitar la tercería. -/
  | sigueSinAdjudicar
  deriving Repr, DecidableEq

/-- Art. 325: con título "suspende el procedimiento de ejecución coactiva hasta que la o el juzgador
competente, resuelva, salvo que la o el ejecutor prefiera embargar otros bienes". Con protesta, "no
se suspende la coactiva, pero si llega a verificarse el remate, no surtirá efecto ni podrá ordenar
la adjudicación, mientras no se tramite la tercería". -/
def efectoDeLaExcluyente (prefiereOtrosBienes : Bool) :
    TerceriaExcluyente → EfectoDeLaTerceriaExcluyente
  | .conTitulo => if prefiereOtrosBienes then .sigueConOtrosBienes else .suspende
  | .conProtesta _ => .sigueSinAdjudicar

/-- Solo quien muestra el título detiene el cobro. -/
theorem solo_el_titulo_suspende (b : Bool) (t : TerceriaExcluyente)
    (h : efectoDeLaExcluyente b t = .suspende) : t = .conTitulo := by
  cases t with
  | conTitulo => rfl
  | conProtesta d => simp [efectoDeLaExcluyente] at h

/-- Art. 326: si se desecha, la o el tercerista paga las costas y "los intereses calculados al máximo
convencional, sobre la cantidad consignada por la o el postor, cuya oferta haya sido declarada
preferente". Los intereses entran ya calculados, porque el artículo no dice cómo se prorratea la
tasa anual. -/
def cargoPorTerceriaDesechada (costas interesesAlMaximoConvencional : Nat) : Nat :=
  costas + interesesAlMaximoConvencional

/-! ## Arts. 327 a 329: excepciones -/

/-- Las ocho excepciones del Art. 328. -/
inductive ExcepcionALaCoactiva where
  | incompetencia
  | ilegitimidadDePersoneria
  | inexistenciaOExtincion
  | noSerDeudor
  | reclamoPendiente
  | facilidadesEnTramiteOAlDia
  | eficaciaSuspendida
  | duplicacionDeTitulos
  deriving Repr, DecidableEq

/-- Art. 328: "únicamente puede oponerse las siguientes excepciones". Número de cada una. -/
def numeroDeLaExcepcion : ExcepcionALaCoactiva → Nat
  | .incompetencia => 1
  | .ilegitimidadDePersoneria => 2
  | .inexistenciaOExtincion => 3
  | .noSerDeudor => 4
  | .reclamoPendiente => 5
  | .facilidadesEnTramiteOAlDia => 6
  | .eficaciaSuspendida => 7
  | .duplicacionDeTitulos => 8

/-- Dos excepciones distintas llevan números distintos. -/
theorem numero_identifica_la_excepcion (a b : ExcepcionALaCoactiva)
    (h : numeroDeLaExcepcion a = numeroDeLaExcepcion b) : a = b := by
  cases a <;> cases b <;> simp_all [numeroDeLaExcepcion]

/-- Excepción tributaria que corresponde a cada una (Código Tributario, Art. 212). La inexistencia y
la extinción, que aquí van juntas, allá son dos. -/
def excepcionTributariaEquivalente : ExcepcionALaCoactiva → Option CodigoTributario.ExcepcionCoactiva
  | .incompetencia => some .incompetencia
  | .ilegitimidadDePersoneria => some .ilegitimidadDePersoneria
  | .inexistenciaOExtincion => some .inexistenciaDeLaObligacion
  | .noSerDeudor => some .noSerDeudor
  | .reclamoPendiente => some .reclamoPendiente
  | .facilidadesEnTramiteOAlDia => some .facilidadesEnTramiteOAlDia
  | .eficaciaSuspendida => none
  | .duplicacionDeTitulos => some .duplicacionDeTitulos

/-- La única excepción propia del COA es que el acto que se cobra esté suspendido. -/
theorem solo_la_suspension_es_propia (e : ExcepcionALaCoactiva) :
    excepcionTributariaEquivalente e = none ↔ e = .eficaciaSuspendida := by
  cases e <;> decide

/-- Al revés, la nulidad del auto de pago se alega en tributos y aquí no aparece. -/
theorem nulidad_del_auto_no_esta (e : ExcepcionALaCoactiva) :
    excepcionTributariaEquivalente e ≠ some .nulidadDelAutoDePago := by
  cases e <;> decide

/-- Art. 328, número 6: "Hallarse en trámite la petición de facilidades para el pago o no estar
vencido ninguno de los plazos concedidos, ni en mora de alguno de los dividendos
correspondientes." La segunda parte supone que las facilidades se concedieron. Es el texto del Art.
212, numeral 7, del Código Tributario. -/
def excepcionPorFacilidades (enTramite facilidadesConcedidas plazoVencido dividendoEnMora : Bool) :
    Bool :=
  enTramite || (facilidadesConcedidas && !plazoVencido && !dividendoEnMora)

/-- Quien está al día en sus cuotas tiene la excepción; quien nunca pidió facilidades, no. -/
example : excepcionPorFacilidades false true false false = true ∧
    excepcionPorFacilidades false true false true = false ∧
    excepcionPorFacilidades false false false false = false := by decide

/-- Demanda de excepciones que se presenta al ejecutor. -/
structure DemandaDeExcepciones where
  justificaQueSeInterpuso : Bool
  sonDelArt328 : Bool
  garantiasRendidas : Bool
  deriving Repr, DecidableEq

/-- Art. 327: la demanda "interrumpe el procedimiento de ejecución coactiva únicamente" si se
justifica que "ha sido interpuesta", que las excepciones "corresponden a las previstas en este
Código" y que "Se han rendido las garantías previstas". -/
def interrumpeElCobro (d : DemandaDeExcepciones) : Bool :=
  d.justificaQueSeInterpuso && d.sonDelArt328 && d.garantiasRendidas

/-- El Art. 327 no dice cuáles son "las garantías previstas". Se toma la consignación del diez por
ciento del COGEP, Art. 317 (I-2027). -/
def garantiaParaInterrumpir (deuda intereses costas consignado : Nat) : Bool :=
  COGEP.excepcionesSuspendenLaCoactiva deuda intereses costas consignado

/-- Demandar sin consignar no detiene el cobro. -/
theorem sin_garantia_sigue_el_cobro (d : DemandaDeExcepciones) (h : d.garantiasRendidas = false) :
    interrumpeElCobro d = false := by
  simp [interrumpeElCobro, h]

/-- Art. 329: la demanda se interpone "ante la o el juzgador competente, dentro de veinte días". El
artículo no dice desde cuándo ni si son hábiles; aquí son hábiles desde la notificación de la orden
de pago inmediato (I-2025). -/
def excepcionesOportunas (cal : COGEP.Calendario) (notificacionDeLaOrden demanda : Nat) : Bool :=
  COGEP.enTermino cal 20 notificacionDeLaOrden demanda

/-- La orden se notifica un lunes: hay hasta el lunes de cuatro semanas después. -/
example : excepcionesOportunas (COGEP.semanaHabil []) 0 28 = true ∧
    excepcionesOportunas (COGEP.semanaHabil []) 0 29 = false := by decide

end LeyesEcuador.COA
