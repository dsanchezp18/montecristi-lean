import LeyesEcuador.Basico

/-!
# Zona costera, incentivos y reparación integral (COAM, Arts. 265 a 296)

Autor: Daniel Sánchez

Art. 265:

> Se prohíbe la construcción, con carácter permanente, de edificaciones en la playa.

Playa y franja costera (Arts. 265 a 276), incentivos (Arts. 284 y 285) y reparación de daños
(Arts. 290 a 296). Lean prueba que una aprobación de medidas que no reparan integralmente nunca
vale.
-/

namespace LeyesEcuador.CodigoAmbiente

/-! ## Arts. 265 a 268: a quién pertenece la costa -/

inductive ZonaCostera where
  | playaDeMar
  | franjaAdyacente
  | terrenoGanadoAlMarOIslaNueva
  | restoDeLaZonaCostera
  deriving Repr, DecidableEq

/-- Art. 267: los particulares pueden ser dueños de predios "que no constituya playa ni franja
adyacente de titularidad del Estado". Art. 268: "Pertenecerán al Estado los terrenos ganados al
mar". Los derechos anteriores se respetan aparte (I-3910). -/
def admiteNuevaPropiedadPrivada : ZonaCostera → Bool
  | .restoDeLaZonaCostera => true
  | _ => false

/-- Art. 265: se exceptúan de la prohibición de edificar en la playa "las obras que el Estado
construya por razones de defensa, seguridad u otras", que "deberán cumplir con la normativa
ambiental vigente". -/
def edificacionPermanenteEnPlaya (delEstado porDefensaSeguridadUOtras cumpleNormas : Bool) : Bool :=
  delEstado && porDefensaSeguridadUOtras && cumpleNormas

theorem particular_no_edifica_en_playa (d c : Bool) :
    edificacionPermanenteEnPlaya false d c = false := by
  simp [edificacionPermanenteEnPlaya]

/-- Art. 265: se respetan los derechos reales anteriores "siempre y cuando no se encuentren
ubicados en zonas de riesgo". -/
def derechoAnteriorEnPlayaSeRespeta (anterior enZonaDeRiesgo : Bool) : Bool :=
  anterior && !enZonaDeRiesgo

/-- Art. 266: en la franja se otorgan concesiones "con el aval del Gobierno Autónomo
Descentralizado competente de no estar ubicado en zonas de riesgo". -/
def puedeConcesionarse (avalDeNoRiesgo : Bool) : Bool := avalDeNoRiesgo

/-! ## Arts. 269 y 276: prohibiciones -/

/-- Art. 269, numeral 3: no se estacionan ni circulan vehículos a motor, salvo en zonas
destinadas; "Se exceptúa también la circulación de vehículos por razones de mantenimiento,
ejecución de obras, seguridad, atención de emergencias u otras que señale la ley". -/
def vehiculoPermitido (enZonaDestinada circulaPorRazonExceptuada estacionado : Bool) : Bool :=
  if estacionado then enZonaDestinada else circulaPorRazonExceptuada

inductive OrigenDelRuido where
  | emergenciaMilitarODefensa
  /-- En intensidad tolerable y con autorización. -/
  | eventoAutorizadoTolerable
  | otro
  deriving Repr, DecidableEq

/-- Art. 269, numeral 4: se prohíben ruidos "superiores a los niveles permisibles regulados para
el efecto", salvo emergencias, maniobras militares, seguridad, defensa o eventos autorizados. -/
def ruidoPermitido (sobreElLimite : Bool) (origen : OrigenDelRuido) : Bool :=
  !sobreElLimite || origen != .otro

/-- Art. 276, numeral 2: no se extrae ni comercia coral, "exceptuando la recolección de muestras
para fines científicos y de investigación debidamente autorizada". -/
def extraccionDeCoralLicita (muestraCientifica autorizada : Bool) : Bool :=
  muestraCientifica && autorizada

/-! ## Arts. 284 y 285: incentivos -/

/-- Art. 284: incentivo a dueños de predios con vegetación nativa, "siempre que el destino de
estos predios sea la conservación y protección de dichas áreas". -/
def recibeIncentivoDeConservacion (vegetacionNativa destinadoAConservacion : Bool) : Bool :=
  vegetacionNativa && destinadoAConservacion

/-- Art. 285: "Bajo ningún concepto se entregará el incentivo forestal cuando se encuentren en:"
ecosistemas frágiles, áreas protegidas, zonas de protección permanente o áreas con otro
incentivo. -/
def recibeIncentivoForestal (ecosistemaFragil areaProtegida proteccionPermanente
    otroIncentivo : Bool) : Bool :=
  !(ecosistemaFragil || areaProtegida || proteccionPermanente || otroIncentivo)

theorem area_protegida_sin_incentivo_forestal (a b c : Bool) :
    recibeIncentivoForestal a true b c = false := by
  simp [recibeIncentivoForestal]

/-! ## Art. 290: a quién se atribuye el daño -/

inductive Imputado where
  | controlDeLaActividad
  | matrizDelGrupo (decideSobreLasDemas fraudeOAbuso : Bool)
  | administrador (danoEnSuGestion : Bool)
  | heredero
  | socioDeExtinguida
  deriving Repr, DecidableEq

/-- Art. 290: responde quien controla la actividad; la matriz del grupo que decide sobre las
demás o en fraude; los administradores son "responsables solidarios de obligaciones pendientes
establecidas por daños ambientales generados durante su gestión"; herederos y socios asumen lo
pecuniario "de conformidad con la ley". Para la matriz, `true` significa que la responsabilidad
"podrá extenderse" a ella. -/
def respondeDelDano : Imputado → Bool
  | .controlDeLaActividad => true
  | .matrizDelGrupo decide_ fraude => decide_ || fraude
  | .administrador enSuGestion => enSuGestion
  | .heredero => true
  | .socioDeExtinguida => true

/-! ## Arts. 291 a 296: aviso, reparación y actuación subsidiaria -/

/-- Art. 291: los daños se comunican "dentro de las 24 horas posteriores a la ocurrencia o
existencia de daños ambientales dentro de sus áreas de operación". -/
def avisoATiempo (horas : Nat) : Bool := decide (horas ≤ 24)

inductive Medida where
  | contingenciaMitigacionYCorreccion
  | remediacionYRestauracion
  | compensacionEIndemnizacion
  | seguimientoYEvaluacion
  deriving Repr, DecidableEq

/-- Art. 292: las medidas se adoptan "en este orden". -/
def orden : Medida → Nat
  | .contingenciaMitigacionYCorreccion => 1
  | .remediacionYRestauracion => 2
  | .compensacionEIndemnizacion => 3
  | .seguimientoYEvaluacion => 4

/-- Art. 292: si aun aplicadas las medidas no es posible volver al estado anterior, "se procederá
con las medidas compensatorias e indemnizatorias". -/
def procedeCompensar (seAplicaronLasMedidas volvioAlEstadoAnterior : Bool) : Bool :=
  seAplicaronLasMedidas && !volvioAlEstadoAnterior

inductive Lugar where
  | enElSitio
  | contiguoAdyacenteOCercano
  deriving Repr, DecidableEq

/-- Art. 292 (incluye el 292.A): "La restauración de la naturaleza se realizará in situ. Si el
daño es permanente o irreversible, la restauración se realizará en lugar contiguo o adyacente o
cercano." -/
def lugarDeRestauracion (permanenteOIrreversible : Bool) : Lugar :=
  if permanenteOIrreversible then .contiguoAdyacenteOCercano else .enElSitio

/-- Art. 294: el Estado actúa subsidiariamente en cualquiera de los cinco casos, entre ellos
"Cuando no se haya podido identificar al operador responsable". El peligro de nuevos daños cuenta
cuando además "el operador responsable no pueda o no los asuma". -/
def intervieneElEstado (noReparado sinResponsable incumpleElPlan urgente peligroDeNuevosDanos
    operadorNoPuedeONoAsume : Bool) : Bool :=
  noReparado || sinResponsable || incumpleElPlan || urgente ||
    (peligroDeNuevosDanos && operadorNoPuedeONoAsume)

/-- Art. 296: "La aprobación de las medidas ejecutadas que no hayan reparado integralmente los
daños ambientales será nula de pleno derecho." -/
def aprobacionValida (aprobada reparoIntegralmente : Bool) : Bool :=
  aprobada && reparoIntegralmente

theorem sin_reparacion_integral_es_nula (a : Bool) : aprobacionValida a false = false := by
  simp [aprobacionValida]

end LeyesEcuador.CodigoAmbiente
