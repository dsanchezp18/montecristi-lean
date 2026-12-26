import LeyesEcuador.Constitucion.Ambiente
import LeyesEcuador.COGEP.Terminos

/-!
# Autorizaciones de uso y aprovechamiento (Ley Orgánica de Recursos Hídricos, Arts. 6, 23, 60, 63, 76, 87, 89 a 91, 93, 95, 96, 125, 127 y 132)

Autor: Daniel Sánchez

Cuándo hace falta una autorización, cuánto dura, cómo se renueva, qué se comprueba antes de darla,
en cuánto tiempo debe resolver la Autoridad Única del Agua y si la autorización pasa a otra persona.

Las duraciones se cuentan en meses: veinte años son 240. Los plazos de meses usan el calendario de
`COGEP.ultimoDiaDelPlazo` (Código Civil, Art. 33).

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

open COGEP (Fecha ultimoDiaDelPlazo enPlazo)

/-! ## Arts. 60, 63, 89, 91 y 93: cuándo hace falta autorización -/

/-- Toma de agua para consumo humano sin obras que la desvíen. -/
structure TomaParaConsumoHumano where
  desviaDelCauce : Bool
  descargaVertidos : Bool
  alteraLaCalidad : Bool
  disminuyeMuchoLaCantidad : Bool
  afectaATerceros : Bool
  cumpleLosParametros : Bool
  deriving DecidableEq, Repr

/-- Art. 60: hay "libre acceso y uso del agua superficial o subterránea para consumo humano, siempre
que no se desvíen de su cauce ni se descarguen vertidos ni se produzca alteración en su calidad o
disminución significativa en su cantidad ni se afecte a derechos de terceros", dentro de los
parámetros de las dos autoridades. -/
def libreAcceso (t : TomaParaConsumoHumano) : Bool :=
  !t.desviaDelCauce && !t.descargaVertidos && !t.alteraLaCalidad && !t.disminuyeMuchoLaCantidad &&
    !t.afectaATerceros && t.cumpleLosParametros

/-- Almacenamiento de agua lluvia. -/
structure AguaLluvia where
  /-- Fines domésticos o de riego para la soberanía alimentaria. -/
  finPermitido : Bool
  perjudicaATerceros : Bool
  afectaCaucesPublicos : Bool
  volumen : Nat
  deriving DecidableEq, Repr

/-- Art. 63: cualquiera almacena agua lluvia "para fines domésticos y de riego para soberanía
alimentaria, siempre que no perjudique a terceros y afecte a la cantidad y calidad que circule por
los cauces públicos". `limite` es "el volumen de agua que puede almacenarse sin necesidad de
autorización", que fija la Autoridad. La ley escribe una sola negación para las dos condiciones; se
lee que tampoco debe afectar a los cauces (I-2905). -/
def lluviaSinAutorizacion (limite : Nat) (a : AguaLluvia) : Bool :=
  a.finPermitido && !a.perjudicaATerceros && !a.afectaCaucesPublicos && decide (a.volumen ≤ limite)

/-- Qué se hace con el agua. -/
inductive ActividadConAgua where
  | consumoHumano (t : TomaParaConsumoHumano)
  | aguaLluvia (limite : Nat) (a : AguaLluvia)
  /-- Riego, acuicultura o abrevadero de la soberanía alimentaria. -/
  | soberaniaAlimentaria
  | aprovechamientoProductivo
  | eventoRecreativo (consuntivo : Bool)
  deriving DecidableEq, Repr

/-- Art. 89: "El uso del agua de acuerdo con la definición del artículo anterior contará con la
respectiva autorización". Art. 93: "Para el aprovechamiento productivo del agua se requerirá de la
autorización administrativa que otorga la Autoridad Única del Agua". Art. 91: los eventos recreativos
"que supongan un uso no consuntivo del agua no requerirán la previa autorización". -/
def necesitaAutorizacion : ActividadConAgua → Bool
  | .consumoHumano t => !libreAcceso t
  | .aguaLluvia limite a => !lluviaSinAutorizacion limite a
  | .soberaniaAlimentaria => true
  | .aprovechamientoProductivo => true
  | .eventoRecreativo consuntivo => consuntivo

/-- La ley pide más que la Constitución: el Art. 318 exige autorización para los fines productivos y
el Art. 89 también para el riego de la soberanía alimentaria. -/
theorem la_ley_pide_mas_autorizaciones :
    (Constitucion.requiereAutorizacion .productivo = true ∧
        necesitaAutorizacion .aprovechamientoProductivo = true) ∧
      (Constitucion.requiereAutorizacion .riego = false ∧
        necesitaAutorizacion .soberaniaAlimentaria = true) := by decide

/-- Desviar el cauce basta para perder el libre acceso, aunque el agua sea para beber. -/
theorem desviar_exige_autorizacion (t : TomaParaConsumoHumano) (h : t.desviaDelCauce = true) :
    necesitaAutorizacion (.consumoHumano t) = true := by
  simp [necesitaAutorizacion, libreAcceso, h]

/-! ## Art. 87: duración -/

/-- Art. 87: autorizaciones "por su duración". -/
inductive TipoDeAutorizacion where
  | consumoHumano
  | soberaniaAlimentaria
  | productiva
  | ocasional
  deriving DecidableEq, Repr

/-- Plazo de cada tipo, en meses. Art. 87: para consumo humano "el plazo será de veinte años
renovable por períodos sucesivos iguales"; para riego, acuicultura y abrevadero, "un plazo no mayor
de diez años"; para actividades productivas, "un plazo de hasta diez años"; y las ocasionales, "un
plazo no mayor de dos años no renovables, sobre recursos sobrantes o remanentes". -/
def plazoDeLaLey : TipoDeAutorizacion → Nat
  | .consumoHumano => 240
  | .soberaniaAlimentaria => 120
  | .productiva => 120
  | .ocasional => 24

/-- Si `meses` es un plazo válido (`none` es un plazo indefinido).

El de consumo humano es exacto y los demás son un máximo. La Autoridad puede "modificar motivadamente
los plazos determinados en este artículo" (Art. 87): `modificado` es el plazo que puso en lugar del de
la ley (I-2906). Art. 6, literal f): se prohíbe "El otorgamiento de autorizaciones perpetuas o de
plazo indefinido para el uso o aprovechamiento del agua". -/
def plazoValido (t : TipoDeAutorizacion) (modificado meses : Option Nat) : Bool :=
  match meses with
  | none => false
  | some m =>
    let p := modificado.getD (plazoDeLaLey t)
    decide (0 < m) && decide (m ≤ p) && (t != .consumoHumano || m == p)

/-- Ninguna modificación de plazos permite una autorización indefinida. -/
theorem nunca_indefinida (t : TipoDeAutorizacion) (modificado : Option Nat) :
    plazoValido t modificado none = false := rfl

/-- Sin modificación, ninguna autorización pasa de veinte años. -/
theorem maximo_veinte_anios (t : TipoDeAutorizacion) (m : Nat)
    (h : plazoValido t none (some m) = true) : m ≤ 240 := by
  have hp : plazoDeLaLey t ≤ 240 := by cases t <;> decide
  simp only [plazoValido, Option.getD_none, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Diez años es el borde de una autorización productiva. Para consumo humano, diez años no es un
plazo válido: son veinte. -/
example : plazoValido .productiva none (some 120) = true ∧
    plazoValido .productiva none (some 121) = false ∧
    plazoValido .consumoHumano none (some 120) = false ∧
    plazoValido .consumoHumano none (some 240) = true := by decide

/-! ## Arts. 87 y 127: renovación -/

/-- Lo que se mira para renovar. -/
structure Renovacion where
  mesesOriginales : Nat
  mesesNuevos : Nat
  /-- El tiempo de inversión de la actividad justifica más de un período. -/
  inversionJustificaMasPeriodos : Bool := false
  constaEnElPlanNacional : Bool := false
  /-- Art. 127: requisitos del Reglamento, obligaciones de la ley y condiciones de la autorización. -/
  cumplioRequisitosYObligaciones : Bool := false
  deriving DecidableEq, Repr

/-- `n` es uno o más períodos de `periodo` meses. -/
def esMultiplo (periodo n : Nat) : Bool := decide (0 < n) && decide (0 < periodo) && n % periodo == 0

/-- Art. 87: el consumo humano se renueva "por períodos sucesivos iguales" y el riego, "por igual
periodo". Las productivas son "renovables por igual o más periodos dependiendo del tiempo de inversión
de la actividad productiva, siempre que conste en el Plan Nacional de Desarrollo". Las ocasionales no
se renuevan. Art. 127: las productivas "podrán renovarse a su vencimiento, siempre y cuando se hayan
cumplido los requisitos establecidos en el Reglamento", las obligaciones y las condiciones.

Que conste en el Plan se exige a toda renovación productiva (I-2907) y la ley no limita cuántas veces
se renueva el riego (I-2908). -/
def renovable (t : TipoDeAutorizacion) (r : Renovacion) : Bool :=
  match t with
  | .consumoHumano => r.mesesNuevos == r.mesesOriginales
  | .soberaniaAlimentaria => r.mesesNuevos == r.mesesOriginales
  | .productiva =>
    r.constaEnElPlanNacional && r.cumplioRequisitosYObligaciones &&
      (r.mesesNuevos == r.mesesOriginales ||
        (r.inversionJustificaMasPeriodos && esMultiplo r.mesesOriginales r.mesesNuevos))
  | .ocasional => false

/-- Una actividad productiva fuera del Plan Nacional de Desarrollo no renueva, aunque haya cumplido
todo. -/
theorem sin_plan_no_se_renueva (r : Renovacion) (h : r.constaEnElPlanNacional = false) :
    renovable .productiva r = false := by simp [renovable, h]

/-- Duración total después de `veces` renovaciones por el mismo período. -/
def duracionTotal (meses veces : Nat) : Nat := meses * (veces + 1)

/-- Las renovaciones no cambian que cada plazo sea finito, pero suman sin techo: dado cualquier número
de meses, hay un número de renovaciones de veinte años que lo pasa. -/
theorem consumo_humano_sin_techo (n : Nat) : ∃ veces, n < duracionTotal 240 veces :=
  ⟨n, by simp only [duracionTotal]; omega⟩

/-- Renovar por dos períodos de diez años pide que la inversión lo justifique además de constar en el
Plan. Con ellos, una autorización de diez años llega a treinta. -/
example : renovable .productiva
      { mesesOriginales := 120, mesesNuevos := 240, inversionJustificaMasPeriodos := true,
        constaEnElPlanNacional := true, cumplioRequisitosYObligaciones := true } = true ∧
    renovable .productiva
      { mesesOriginales := 120, mesesNuevos := 240, constaEnElPlanNacional := true,
        cumplioRequisitosYObligaciones := true } = false ∧
    duracionTotal 120 2 = 360 := by decide

/-! ## Arts. 23, 76, 90 y 95: condiciones para otorgarla -/

/-- Lo que verifica la Autoridad antes de otorgar una autorización. -/
structure Condiciones where
  respetaLaPrelacion : Bool
  cantidadCertificada : Bool
  calidadCertificada : Bool
  /-- Ya se puso en marcha el proceso de certificación de calidad en esa zona. -/
  certificacionDeCalidadImplementada : Bool
  estudiosAprobados : Bool
  asumeDaniosAmbientales : Bool
  /-- Arts. 90 y 95, literal d): se obliga a contribuir al buen manejo del agua autorizada. -/
  seObligaAlBuenManejo : Bool
  usoInmediatoOEnPlazoFijado : Bool
  /-- Art. 76: la resolución establece y considera el caudal ecológico. -/
  fijaElCaudalEcologico : Bool
  /-- Art. 23, literal ñ): la Agencia de Regulación y Control informó a favor antes de otorgarla. -/
  informeFavorableDeLaAgencia : Bool
  deriving DecidableEq, Repr

/-- Art. 90: "Que se respete el orden de prelación establecido en la Constitución y esta Ley"; "Que
se haya certificado, la disponibilidad del agua en calidad y cantidad suficientes"; que los estudios
"hayan sido aprobados previamente por la Autoridad Única del Agua"; "Que el beneficiario se
responsabilice por la prevención y mitigación de los daños ambientales que ocasione, y se obligue a
contribuir al buen manejo del agua autorizada"; y "Que la utilización del agua sea inmediata o en un
plazo determinado". Art. 95: pide lo mismo para el aprovechamiento productivo, con "Respeto a la
prelación de usos y la prioridad de aprovechamientos productivos del agua". La certificación de
calidad se implementa "de manera progresiva" (Arts. 90 y 95): donde no existe todavía, no se exige
(I-2909). Art. 76: la resolución "deberá establecer y considerar el caudal ecológico que fue
determinado para ello". Art. 23, literal ñ): a la Agencia de Regulación y Control le toca "Emitir
informe previo vinculante para el otorgamiento de las autorizaciones para todos los usos y
aprovechamientos del agua". -/
def otorgable (c : Condiciones) : Bool :=
  c.respetaLaPrelacion && c.cantidadCertificada &&
    (c.calidadCertificada || !c.certificacionDeCalidadImplementada) && c.estudiosAprobados &&
    c.asumeDaniosAmbientales && c.seObligaAlBuenManejo && c.usoInmediatoOEnPlazoFijado &&
    c.fijaElCaudalEcologico && c.informeFavorableDeLaAgencia

/-- La cantidad se certifica siempre; solo la calidad espera a que haya proceso de certificación. -/
theorem la_cantidad_no_espera (c : Condiciones) (h : c.cantidadCertificada = false) :
    otorgable c = false := by simp [otorgable, h]

/-- El informe de la Agencia es vinculante: sin él a favor no hay autorización, aunque se cumpla todo lo
demás. -/
theorem sin_informe_favorable_no_se_otorga (c : Condiciones)
    (h : c.informeFavorableDeLaAgencia = false) : otorgable c = false := by simp [otorgable, h]

/-- Todo en regla menos el compromiso con el buen manejo del agua: no se otorga. -/
example :
    let c : Condiciones :=
      { respetaLaPrelacion := true, cantidadCertificada := true, calidadCertificada := true,
        certificacionDeCalidadImplementada := true, estudiosAprobados := true,
        asumeDaniosAmbientales := true, seObligaAlBuenManejo := true,
        usoInmediatoOEnPlazoFijado := true, fijaElCaudalEcologico := true,
        informeFavorableDeLaAgencia := true }
    otorgable c = true ∧ otorgable { c with seObligaAlBuenManejo := false } = false := by decide

/-! ## Art. 125: plazo para resolver -/

/-- Una solicitud de autorización o de servidumbre. -/
structure Tramite where
  recepcion : Fecha
  hayOposicion : Bool := false
  /-- Fecha en que se entregaron los proyectos, si los hubo. -/
  entregaDeProyectos : Option Fecha := none
  deriving DecidableEq, Repr

/-- Último día para resolver. Art. 125: "un plazo máximo de tres meses a partir de la fecha de
recepción de la solicitud para uso y de tres meses adicionales en caso de existir objeciones u
oposición y tres meses a partir de la entrega de los proyectos". Con proyectos rige la fecha más
tardía de las dos (I-2910). El Código Orgánico Administrativo, posterior, derogó las disposiciones sobre
procedimiento administrativo; se mantiene este plazo porque es propio del trámite del agua (I-2925). -/
def limiteParaResolver (t : Tramite) : Fecha :=
  let base := ultimoDiaDelPlazo t.recepcion (if t.hayOposicion then 6 else 3)
  match t.entregaDeProyectos with
  | none => base
  | some e =>
    let porProyectos := ultimoDiaDelPlazo e 3
    if base.noDespuesDe porProyectos then porProyectos else base

theorem no_despues_del_mayor (a b : Fecha) :
    a.noDespuesDe (if a.noDespuesDe b then b else a) = true := by
  split
  · assumption
  · simp [Fecha.noDespuesDe]

/-- La entrega de proyectos nunca adelanta el vencimiento. -/
theorem los_proyectos_no_acortan (t : Tramite) :
    (limiteParaResolver { t with entregaDeProyectos := none }).noDespuesDe (limiteParaResolver t) =
      true := by
  cases h : t.entregaDeProyectos with
  | none => simp [limiteParaResolver, h, Fecha.noDespuesDe]
  | some e =>
    simp only [limiteParaResolver, h]
    exact no_despues_del_mayor _ _

/-- Una solicitud recibida el 30 de noviembre de 2026 se resuelve hasta el 28 de febrero de 2027; con
oposición, hasta el 30 de mayo. -/
example : limiteParaResolver { recepcion := ⟨2026, 11, 30⟩ } = ⟨2027, 2, 28⟩ ∧
    limiteParaResolver { recepcion := ⟨2026, 11, 30⟩, hayOposicion := true } = ⟨2027, 5, 30⟩ := by
  decide

/-! ## Art. 127: cambio de caudal -/

/-- Art. 127: para aumentar o disminuir el caudal "procede la modificación de la autorización, siempre
y cuando haya la disponibilidad del agua y no se altere la prelación establecida en la
Constitución". Solo vale para el mismo uso o aprovechamiento. -/
def cambioDeCaudalProcede (mismoUso hayDisponibilidad alteraLaPrelacion : Bool) : Bool :=
  mismoUso && hayDisponibilidad && !alteraLaPrelacion

/-- Art. 87, literal a): las autorizaciones para consumo humano "podrán modificarse en relación con las
variaciones demográficas y de caudales" durante sus veinte años. -/
def consumoHumanoModificable (cambioLaPoblacion cambioElCaudal : Bool) : Bool :=
  cambioLaPoblacion || cambioElCaudal

/-! ## Art. 96: la autorización no se transfiere -/

/-- Cómo llega el predio, el negocio o la autorización a otra persona. -/
inductive Traspaso where
  /-- Venta o cesión de la autorización misma. -/
  | cesionDeLaAutorizacion
  | muerteDelTitular
  | cambioDeDuenio (actualizoLaAutorizacion : Bool)
  deriving DecidableEq, Repr

/-- Art. 96: la autorización "es intransferible, con excepción de la sucesión por causa de muerte
siempre que se mantenga el destino para el cual se otorgó". Si cambia el dueño de la tierra o del
negocio y se mantiene el destino, "deberá actualizar la autorización cumpliendo los requisitos
previstos en el Reglamento". -/
def conservaLaAutorizacion (mantieneElDestino : Bool) : Traspaso → Bool
  | .cesionDeLaAutorizacion => false
  | .muerteDelTitular => mantieneElDestino
  | .cambioDeDuenio actualizo => mantieneElDestino && actualizo

/-- Cambiar el destino hace perder la autorización en todos los traspasos. -/
theorem cambiar_el_destino_la_pierde (t : Traspaso) : conservaLaAutorizacion false t = false := by
  cases t <;> rfl

/-! ## Art. 132: obras -/

/-- Art. 132: las obras que cumplen las especificaciones "serán aprobadas por la Autoridad Única del
Agua en un plazo de sesenta días". Es un plazo: corre en días de calendario. -/
def aprobacionDeObrasATiempo (presentacion aprobacion : Nat) : Bool :=
  enPlazo 60 presentacion aprobacion

/-- Art. 132: quien no usa el caudal "deberá notificar a la Autoridad Única del Agua para que se
proceda con la cancelación de la misma; caso contrario, será sancionado". -/
def sancionPorNoAvisar (usaElCaudal aviso : Bool) : Bool := !usaElCaudal && !aviso

example : aprobacionDeObrasATiempo 0 60 = true ∧ aprobacionDeObrasATiempo 0 61 = false := by decide

/-- La aprobación del mismo día está a tiempo. -/
example : aprobacionDeObrasATiempo 5 5 = true := by decide

end LeyesEcuador.RecursosHidricos
