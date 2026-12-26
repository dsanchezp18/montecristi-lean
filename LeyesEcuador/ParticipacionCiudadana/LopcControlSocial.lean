import LeyesEcuador.LOGJCC.InformacionYDatos

/-!
# Veedurías, observatorios, rendición de cuentas y acceso a la información (Ley Orgánica de Participación Ciudadana, Arts. 79, 80, 84, 86 a 88, 90, 95, 97 y 99)

Autor: Daniel Sánchez

Quién puede integrar una veeduría, sobre qué actividad del Estado se ejerce, quién debe rendir
cuentas y cada cuánto, y cuándo procede la acción de acceso a la información pública. Esta última se
compara con la del Art. 47 de la Ley Orgánica de Garantías Jurisdiccionales (LOGJCC).
-/

namespace LeyesEcuador.ParticipacionCiudadana

/-! ## Arts. 79 y 80: observatorios y consejos consultivos -/

/-- Art. 79: los observatorios se constituyen por personas u organizaciones ciudadanas "que no tengan
conflicto de intereses con el objeto observado". La lista dice, por integrante, si tiene conflicto.
Basta uno para que el observatorio no se constituya bien. -/
def observatorioValido (conflictos : List Bool) : Bool :=
  !conflictos.isEmpty && conflictos.all (!·)

example : observatorioValido [false, false, true] = false := by decide
example : observatorioValido [] = false := by decide

/-- Art. 80: los consejos consultivos se pueden convocar en cualquier momento, y "Su función es
meramente consultiva." La autoridad decide lo mismo con o sin su opinión favorable. -/
def decisionTrasElConsejo (decisionDeLaAutoridad _opinionDelConsejo : Bool) : Bool :=
  decisionDeLaAutoridad

theorem consejo_consultivo_no_obliga (d a b : Bool) :
    decisionTrasElConsejo d a = decisionTrasElConsejo d b := rfl

/-! ## Arts. 84, 86 y 87: veedurías -/

/-- Art. 84: las veedurías se ejercen "sobre toda la actividad de cualquiera de las funciones del
Estado, salvo en aquellas cuya publicidad esté limitada por mandato constitucional o legal". Un
reglamento que limite la publicidad no las detiene. -/
def actividadSujetaAVeeduria (limiteConstitucional limiteLegal _limiteReglamentario : Bool) : Bool :=
  !(limiteConstitucional || limiteLegal)

theorem reglamento_no_excluye_veeduria : actividadSujetaAVeeduria false false true = true := rfl

/-- La situación de quien quiere ser veedor o veedora. -/
structure AspiranteAVeeduria where
  conflictoDeInteres : Bool
  funcionarioDeLaObservada : Bool
  funcionarioDeUnaVinculada : Bool
  deriving Repr

/-- Art. 86, numeral 1: "Las personas que participen en las veedurías, no podrán tener conflictos de
interés con el objeto observado; ni podrán ser funcionarias o autoridades de las instituciones en
observación o de aquellas vinculadas". -/
def puedeSerVeedor (a : AspiranteAVeeduria) : Bool :=
  !a.conflictoDeInteres && !a.funcionarioDeLaObservada && !a.funcionarioDeUnaVinculada

/-- Art. 86, numeral 3: "El inicio de toda veeduría deberá ser notificado previamente a la
institución observada, con la determinación de las personas que participen; así como, el ámbito,
área o proceso en los que se circunscribirá su accionar." Las fechas son días. -/
def inicioDeVeeduriaValido (equipo : List AspiranteAVeeduria) (notificacion inicio : Nat)
    (nombraPersonas determinaAmbito : Bool) : Bool :=
  !equipo.isEmpty && equipo.all puedeSerVeedor && notificacion < inicio && nombraPersonas
    && determinaAmbito

/-- Un solo funcionario de la institución observada invalida al equipo. -/
theorem un_funcionario_invalida (eq : List AspiranteAVeeduria) (c v : Bool) (n i : Nat) (p a : Bool) :
    inicioDeVeeduriaValido (⟨c, true, v⟩ :: eq) n i p a = false := by
  simp [inicioDeVeeduriaValido, puedeSerVeedor]

/-- Art. 87: "Los informes de las veedurías ciudadanas aprobados por el pleno del Consejo de
Participación Ciudadana de Control Social, que involucren el uso indebido de recursos públicos,
serán remitidos inmediatamente a la Contraloría General del Estado". -/
def seRemiteALaContraloria (aprobadoPorElPleno involucraUsoIndebido : Bool) : Bool :=
  aprobadoPorElPleno && involucraUsoIndebido

/-- El informe que el pleno no aprueba no sale por esta vía, aunque señale un uso indebido. -/
theorem sin_aprobacion_no_se_remite (u : Bool) : seRemiteALaContraloria false u = false := rfl

/-! ## Arts. 88, 90 y 95: rendición de cuentas -/

/-- Quién maneja lo público. -/
inductive SujetoDeCuentas where
  | autoridadElectaODeLibreRemocion
  | empresaPublica
  /-- Persona jurídica privada; los datos son si maneja fondos públicos y si desarrolla actividades
  de interés público. -/
  | privado (manejaFondosPublicos actividadDeInteresPublico : Bool)
  | medioDeComunicacion
  deriving Repr, DecidableEq

/-- Art. 90: "Las autoridades del Estado, electas o de libre remoción, representantes legales de las
empresas públicas o personas jurídicas del sector privado que manejen fondos públicos o desarrollen
actividades de interés público, los medios de comunicación social, a través de sus representantes
legales, están obligados a rendir cuentas". -/
def obligadoARendirCuentas : SujetoDeCuentas → Bool
  | .privado fondos interes => fondos || interes
  | _ => true

/-- Un medio de comunicación rinde cuentas aunque no maneje fondos públicos; otra empresa privada en
la misma situación y sin actividad de interés público, no. -/
theorem medios_siempre_obligados :
    obligadoARendirCuentas .medioDeComunicacion = true ∧
      obligadoARendirCuentas (.privado false false) = false := ⟨rfl, rfl⟩

/-- Art. 88: la ciudadanía podrá "solicitar una vez al año la rendición de cuentas a las instituciones
públicas o privadas que presten servicios públicos, manejen recursos públicos o desarrollen
actividades de interés público, así como a los medios de comunicación social", "siempre que tal
rendición de cuentas no esté contemplada mediante otro procedimiento en la Constitución y las
leyes". A la lista del Art. 90 agrega a quien presta servicios públicos. La vez al año se cuenta por
solicitante e institución (I-2723). -/
def puedeSolicitarCuentas (s : SujetoDeCuentas) (prestaServiciosPublicos : Bool)
    (solicitudesPropiasEsteAnio : Nat) (hayOtroProcedimiento : Bool) : Bool :=
  (obligadoARendirCuentas s || prestaServiciosPublicos) && solicitudesPropiasEsteAnio == 0
    && !hayOtroProcedimiento

example : puedeSolicitarCuentas .empresaPublica true 1 false = false := by decide

/-- A una empresa privada que presta un servicio público se le pueden pedir cuentas. -/
example : puedeSolicitarCuentas (.privado false false) true 0 false = true ∧
    puedeSolicitarCuentas (.privado false false) false 0 false = false := by decide

/-- Art. 95: "La rendición de cuentas se realizará una vez al año y al final de la gestión". La
lista tiene las rendiciones de cada año de gestión. El acto final puede ser a la vez el del último
año. -/
def rendicionCumplida (rendicionesPorAnio : List Nat) (rindioAlFinal : Bool) : Bool :=
  rendicionesPorAnio.all (1 ≤ ·) && rindioAlFinal

/-- Rendir varias veces en un año no cubre otro. -/
example : rendicionCumplida [2, 0, 1, 1] true = false := by decide
example : rendicionCumplida [1, 1, 1, 1] false = false := by decide
example : rendicionCumplida [1, 1, 1, 1] true = true := by decide

/-! ## Arts. 97 y 99: acceso a la información pública -/

/-- Art. 97: quienes manejan la información están obligados a garantizar su acceso "de manera
gratuita, con excepción de los costos de reproducción". Montos en centavos. -/
def cobroPorInformacionValido (cobrado costoDeReproduccion : Nat) : Bool :=
  cobrado ≤ costoDeReproduccion

/-- Lo que se entrega sin reproducir no se puede cobrar. -/
theorem sin_reproduccion_es_gratis (c : Nat) :
    cobroPorInformacionValido c 0 = true ↔ c = 0 := by
  simp [cobroPorInformacionValido]

/-- Art. 99: "Toda persona podrá interponer la acción de acceso a la información pública cuando ésta
haya sido negada expresa o tácitamente, cuando haya sido entregada de forma incompleta, o no sea
fidedigna." -/
def procedeAccesoLopc (negadaExpresaOTacitamente incompleta noFidedigna : Bool) : Bool :=
  negadaExpresaOTacitamente || incompleta || noFidedigna

/-- Todo caso del Art. 99 cabe en el Art. 47 de la LOGJCC: la información que no es fidedigna es la
que esa ley llama alterada. -/
theorem acceso_lopc_dentro_de_logjcc (n i f fuentes reserva : Bool)
    (h : procedeAccesoLopc n i f = true) :
    LOGJCC.procedeAccesoInformacion ⟨n, i || f, fuentes, reserva⟩ = true := by
  cases n <;> cases i <;> cases f <;> simp_all [procedeAccesoLopc, LOGJCC.procedeAccesoInformacion]

/-- La vuelta no vale: negar el acceso a las fuentes abre la acción en la LOGJCC y no está en el
Art. 99. -/
theorem fuentes_solo_en_logjcc :
    LOGJCC.procedeAccesoInformacion ⟨false, false, true, false⟩ = true ∧
      procedeAccesoLopc false false false = false := ⟨rfl, rfl⟩

end LeyesEcuador.ParticipacionCiudadana
