import LeyesEcuador.Basico

/-!
# Patrimonio forestal, páramo, manglar y plantaciones (Código Orgánico del Ambiente, Arts. 89, 94, 99, 103, 104, 108, 109, 111, 113 a 116, 119, 122 a 124 y 135)

Autor: Daniel Sánchez

Qué integra el patrimonio forestal, los usos de suelo prohibidos, el manglar, los títulos
habilitantes, la tasa, el registro y las plantaciones. El Art. 121 (monocultivos) se declaró
inconstitucional.
-/

namespace LeyesEcuador.CodigoAmbiente

inductive Cobertura where
  | bosqueNatural
  | tierraDeAptitudForestal
  | vegetacionNoArborea
  | bosqueProtector
  | bosqueIntervenidoOSecundario
  | tierraDeRestauracion
  | plantacionForestal
  | agroforesteria
  | arbolFueraDelBosque
  | secundarioEnTierraAgropecuaria (asignadoPorElTitular : Bool)
  deriving Repr, DecidableEq

/-- Art. 89: el Patrimonio Forestal Nacional tiene cinco clases, y además, "Para efectos de las
medidas de conservación, promoción y fomento, se considerarán parte del Patrimonio Forestal
Nacional las plantaciones forestales y los sistemas agroforestales de producción, los árboles
fuera del bosque". Los bosques secundarios en tierras agropecuarias entran solo para fomento y si
sus titulares los asignan (I-4628). -/
def esPatrimonioForestal (paraFomento : Bool) : Cobertura → Bool
  | .plantacionForestal | .agroforesteria | .arbolFueraDelBosque => paraFomento
  | .secundarioEnTierraAgropecuaria asignado => paraFomento && asignado
  | _ => true

theorem la_plantacion_solo_para_fomento :
    esPatrimonioForestal false .plantacionForestal = false ∧
      esPatrimonioForestal true .plantacionForestal = true := ⟨rfl, rfl⟩

/-- Art. 94: "Se prohíbe convertir el uso del suelo a usos agropecuarios en las áreas del
Patrimonio Forestal Nacional y las que se encuentren asignadas en los planes de ordenamiento
territorial, tales como bosques naturales y ecosistemas frágiles." Art. 111: "Los permisos de
conversión se entregarán de forma excepcional". Donde rige el Art. 94 no cabe el permiso
(I-3807). -/
def conversionAgropecuaria (enPatrimonioOAsignada necesariaOInevitable conformeAlPlan :
    Bool) : Bool :=
  !enPatrimonioOAsignada && necesariaOInevitable && conformeAlPlan

theorem en_patrimonio_nunca (n c : Bool) : conversionAgropecuaria true n c = false := rfl

inductive Ecosistema where
  | paramo
  | moretal
  | manglar
  | otro
  deriving Repr, DecidableEq

/-- Art. 99: de los páramos, moretales y manglar, "Se prohíbe su afectación, tala y cambio de uso
de suelo, de conformidad con la ley." -/
def afectacionProhibida : Ecosistema → Bool
  | .otro => false
  | _ => true

inductive ViaSobreElManglar where
  | prescripcion
  | compraventa
  | concesion
  | custodiaComunitaria
  | ocupacion
  deriving Repr, DecidableEq

/-- Art. 103: el manglar "está fuera del comercio, no es susceptible de posesión o cualquier otro
medio de apropiación" y "solamente podrá ser aprovechado sosteniblemente mediante concesión
otorgada o renovada por el Ministerio rector del ámbito pesquero". Las comunidades ancestrales
pueden pedir "la custodia y uso sostenible del manglar". La custodia es la segunda vía de
aprovechamiento (I-3808). -/
def permiteAprovecharManglar : ViaSobreElManglar → Bool
  | .concesion | .custodiaComunitaria => true
  | _ => false

theorem el_manglar_no_se_compra : permiteAprovecharManglar .compraventa = false ∧
    permiteAprovecharManglar .prescripcion = false := ⟨rfl, rfl⟩

inductive ActividadEnManglar where
  | controlFitosanitario (conformeAlPlan : Bool)
  | fomentoDeVidaSilvestre
  | turismoNoDestructivo
  | tradicionalNoDestructiva
  | servidumbreDeTransito
  | otraNoDestructiva
  | subsistenciaEInfraestructuraPublica (autorizada reforesta : Bool)
  | camaronera
  deriving Repr, DecidableEq

/-- Art. 104, numeral 1: "Control fitosanitario conforme lo establezca el plan de manejo u otros
instrumentos de conservación". Art. 104, numeral 7: "Otras actividades productivas de subsistencia y
de infraestructura pública que cuenten con la autorización expresa de la Autoridad Ambiental
Nacional y que ofrezcan programas de reforestación y recuperación del ecosistema." La Corte
Constitucional declaró inconstitucional la frase "otras actividades productivas" de la redacción
anterior (I-3809). -/
def permitidaEnManglar : ActividadEnManglar → Bool
  | .controlFitosanitario conforme => conforme
  | .subsistenciaEInfraestructuraPublica autorizada reforesta => autorizada && reforesta
  | .camaronera => false
  | _ => true

/-- Art. 108: las tierras con cobertura boscosa o vegetal nativa "en ningún caso podrán ser
consideradas como ociosas o abandonadas en razón de conservar su cobertura", que "constituye un
hecho positivo de posesión y trabajo eficiente de la tierra": con ella no hay abandono por ninguna
causa (I-4631). -/
def abandonada (conCoberturaNativa abandonoPorOtraCausa : Bool) : Bool :=
  !conCoberturaNativa && abandonoPorOtraCausa

theorem con_cobertura_no_es_ociosa (a : Bool) : abandonada true a = false := rfl

/-- Art. 109: "No se requieren instrumentos de manejo si se realizan actividades dentro del mismo
predio con fines tradicionales, subsistencia o de carácter ritual o ceremonial que no implique
actividad comercial". -/
def requiereInstrumentoDeManejo (mismoPredio tradicionalSubsistenciaORitual comercial : Bool) :
    Bool :=
  !(mismoPredio && tradicionalSubsistenciaORitual && !comercial)

theorem lo_comercial_siempre_requiere (m t : Bool) :
    requiereInstrumentoDeManejo m t true = true := by
  cases m <;> cases t <;> rfl

/-- Art. 111: "El aprovechamiento sin título habilitante se considerará de pleno derecho como
aprovechamiento ilegal o deforestación". Los títulos se ejecutan "de conformidad con un plan de
manejo integral" y bajo las normas de sostenibilidad. -/
def aprovechamientoLegal (tituloHabilitante conPlanIntegral sostenible : Bool) : Bool :=
  tituloHabilitante && conPlanIntegral && sostenible

theorem sin_titulo_es_ilegal (p s : Bool) : aprovechamientoLegal false p s = false := rfl

/-- Art. 113: "Están exentas de la tarifa, las operaciones forestales que se ejecuten a través de
un sistema de certificación forestal voluntaria reconocido por el Estado." y quienes cumplen el
manejo sostenible "tendrán derecho a la devolución de la tarifa". Costo neto de la tasa. -/
def tasaForestalNeta (monto : Centavos) (certificada cumplimientoVerificado : Bool) :
    Centavos :=
  if certificada || cumplimientoVerificado then 0 else monto

theorem la_tasa_neta_no_pasa_del_monto (m : Centavos) (c v : Bool) :
    tasaForestalNeta m c v ≤ m := by
  unfold tasaForestalNeta
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- Art. 114: deben inscribirse los predios y quienes realicen aprovechamiento, acopio,
transporte, comercio o industria forestal, y "Sin dicha inscripción no se podrán ejercer tales
actividades." -/
def puedeEjercerActividadForestal (inscrito : Bool) : Bool := inscrito

/-- Art. 115, numeral 1: los bosques destinados a conservación, manejo o restauración y las
plantaciones "no serán afectables con fines de reforma agraria", salvo fines expropiatorios. -/
def afectablePorReformaAgraria (inscritoOConTitulo finExpropiatorio : Bool) : Bool :=
  !inscritoOConTitulo || finExpropiatorio

/-- Art. 116: las actividades de "aprovechamiento comercial, movilización, acopio,
transformación, exportación y comercialización requerirán de una autorización administrativa"
para los productos no maderables. En las exportaciones "adicionalmente se deberá cumplir con lo
estipulado en los instrumentos internacionales". -/
def productoNoMaderableLicito (autorizacion predioRegistrado esExportacion
    cumpleInstrumentosInternacionales : Bool) : Bool :=
  autorizacion && predioRegistrado && (!esExportacion || cumpleInstrumentosInternacionales)

/-- Art. 119: "Solo procederán las plantaciones forestales con fines de conservación que se
ejecuten con una combinación de especies nativas o con fines de enriquecimiento y aceleración de
la sucesión secundaria o en programas especiales para zonas prioritarias seleccionadas." -/
def plantacionDeConservacionProcede (mezclaDeNativas enriquecimiento programaEspecial : Bool) :
    Bool :=
  mezclaDeNativas || enriquecimiento || programaEspecial

structure Plantacion where
  /-- Reemplazaría bosque natural, vegetación nativa, ecosistema frágil, servidumbre, zona de
  agua, área con incentivo o área protegida. -/
  reemplazaAreaProtectora : Bool
  tierraAsignadaPorElPlan : Bool
  deriving Repr, DecidableEq

/-- Art. 122: "En ningún caso las plantaciones forestales con fines de conservación y producción
afectarán o reemplazarán las áreas cubiertas con bosques naturales" y "Solo se podrán establecer
plantaciones forestales en las tierras asignadas a ese fin por los planes de ordenamiento
territorial". -/
def plantacionPermitida (p : Plantacion) : Bool :=
  !p.reemplazaAreaProtectora && p.tierraAsignadaPorElPlan

theorem nunca_sobre_bosque_natural (a : Bool) : plantacionPermitida ⟨true, a⟩ = false := rfl

inductive Vuelo where
  | arbolDeRegeneracionNatural
  | sistemaAgroforestal
  | bosqueNatural
  deriving Repr, DecidableEq

/-- Art. 124, numeral 2: en sistemas agroforestales y árboles de regeneración natural "no se
requerirá de un plan de manejo". -/
def requierePlanDeManejo : Vuelo → Bool
  | .bosqueNatural => true
  | _ => false

/-- Art. 123, numeral 1: las plantaciones "Deberán obtener las guías de circulación para el
transporte de sus productos". Art. 124, numeral 3: "La movilización de sus productos requerirá de
guía de circulación". -/
def transporteLicito (tieneGuia : Bool) : Bool := tieneGuia

/-- Art. 135: "Se prohíbe la exportación de madera rolliza o en troza proveniente de bosques
naturales, con excepción de la destinada a fines científicos y experimentales, siempre que se
cuente con la autorización respectiva." -/
def exportacionDeTroza (deBosqueNatural cientificaOExperimental autorizada : Bool) : Bool :=
  !deBosqueNatural || (cientificaOExperimental && autorizada)

theorem troza_comercial_de_bosque_natural_nunca (a : Bool) :
    exportacionDeTroza true false a = false := rfl

end LeyesEcuador.CodigoAmbiente
