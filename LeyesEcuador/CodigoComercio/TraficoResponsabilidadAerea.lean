import LeyesEcuador.Basico

/-!
# La responsabilidad en el transporte aéreo (Código de Comercio, Arts. 1298 a 1328)

Autor: Daniel Sánchez

Los plazos están en días de calendario y los montos en centavos. Lean prueba que la distribución
del Art. 1318 no entrega más que el fondo.
-/

namespace LeyesEcuador.CodigoComercio.ResponsabilidadAerea

/-! ## Arts. 1298 a 1306: pasajeros, equipajes y carga -/

inductive Momento where
  | enTerminal
  | embarcando
  | aBordo
  | desembarcando
  | fuera
  deriving Repr, DecidableEq

/-- Art. 1298: responde si el siniestro ocurrió "a bordo de la aeronave o durante las operaciones
de embarque o desembarque". Art. 1299: el embarque va desde que los pasajeros "abandonan el
terminal, muelle o edificio del aeropuerto hasta que ingresan a la aeronave". -/
def cubiertoElPasajero : Momento → Bool
  | .embarcando => true
  | .aBordo => true
  | .desembarcando => true
  | _ => false

/-- Art. 1300: el transporte aéreo comprende el lapso en que las cosas "se hallan bajo la custodia
del transportador". Art. 1301: el transporte de superficie fuera del aeropuerto no se comprende,
pero si se hizo para cargar, entregar o trasbordar "se presumirá, salvo prueba en contrario" que
el daño fue en el vuelo. -/
def seImputaAlVuelo (bajoCustodia enSuperficieFueraDelAeropuerto paraCargaOTrasbordo
    probadoEnSuperficie : Bool) : Bool :=
  bajoCustodia &&
    (!enSuperficieFueraDelAeropuerto || (paraCargaOTrasbordo && !probadoEnSuperficie))

/-- Art. 1304, letra a): no responde "Si el daño sobrevino por lesiones orgánicas o enfermedad del
pasajero"; letra b): por obra exclusiva de terceros, probando que tomó las medidas o que "le fue
imposible tomarlas". Las letras son alternativas (I-4518). -/
def exoneradoDelPasajero (enfermedadDelPasajero soloTerceros medidasOImposibilidad : Bool) : Bool :=
  enfermedadDelPasajero || (soloTerceros && medidasOImposibilidad)

/-- Art. 1304: en cosas y equipajes, no responde en el caso de la letra b) ni "si el daño es
consecuencia de la naturaleza o vicios propios de los objetos transportados". -/
def exoneradoDeLaCosa (vicioPropio soloTerceros medidasOImposibilidad : Bool) : Bool :=
  vicioPropio || (soloTerceros && medidasOImposibilidad)

/-- Art. 1305: la responsabilidad "cesa o se atenúa" si la víctima causó o contribuyó. Art. 1314:
la indemnización se niega o se reduce "en la medida de la referida contribución". El porcentaje es
la contribución de la víctima.
Art. 1305: "La responsabilidad del transportador cesa o se atenúa". -/
def indemnizacionConCulpaDeLaVictima (dano : Centavos) (contribucion : Nat) : Centavos :=
  dano - porcentaje (min contribucion 100) dano

theorem culpa_exclusiva_no_indemniza (d : Centavos) :
    indemnizacionConCulpaDeLaVictima d 100 = 0 := by
  have h : porcentaje (min 100 100) d = d := Nat.mul_div_cancel d (by decide : 0 < 100)
  unfold indemnizacionConCulpaDeLaVictima
  rw [h]
  exact Nat.sub_self _

/-- Art. 1306: la responsabilidad "estará limitada a los montos establecidos mediante regulación",
"salvo que se hayan estipulado para este efecto cantidades mayores". Art. 1328: el explotador no
se ampara en los límites si hubo dolo o hechos temerarios. -/
def topeDeResponsabilidad (regulado : Centavos) (estipulado : Option Centavos)
    (doloOTemeridad : Bool) : Option Centavos :=
  if doloOTemeridad then none else some (max regulado (estipulado.getD 0))

def pagoDelTransportador (dano regulado : Centavos) (estipulado : Option Centavos)
    (doloOTemeridad : Bool) : Centavos :=
  match topeDeResponsabilidad regulado estipulado doloOTemeridad with
  | none => dano
  | some tope => min dano tope

/-- Pactar menos que la regulación no baja el límite. -/
theorem el_pacto_no_reduce (r e : Centavos) :
    ∃ t, topeDeResponsabilidad r (some e) false = some t ∧ r ≤ t :=
  ⟨max r e, rfl, Nat.le_max_left _ _⟩

/-- Art. 1302: "El transportador responderá del daño resultante del retardo en el transporte de
pasajeros, equipos, cosas o mercancías, salvo casos fortuitos o de fuerza mayor".
Art. 1304: tampoco responde si prueba "haber tomado todas las medidas necesarias" o que fue
imposible tomarlas. -/
def respondeDelRetardo (retardo fuerzaMayorComprobada medidasOImposibilidad : Bool) : Bool :=
  retardo && !fuerzaMayorComprobada && !medidasOImposibilidad

/-! ## Arts. 1307 a 1312: protestas y quién responde -/

inductive Reclamo where
  | averiaDeEquipaje
  | averiaDeCarga
  | retardo
  deriving Repr, DecidableEq

/-- Art. 1308: "siete días en lo tocante a equipajes y de catorce días en lo relativo a cosas y
mercancías" desde la recepción; en el retardo, "veintiún días" desde que debieron ponerse a
disposición. -/
def plazoDeProtesta : Reclamo → Nat
  | .averiaDeEquipaje => 7
  | .averiaDeCarga => 14
  | .retardo => 21

/-- Art. 1307: vencido el plazo sin protesta se extingue toda acción "salvo si se probare dolo de
su parte". -/
def conservaLaAccion (r : Reclamo) (protestaEnDia : Option Nat) (dolo : Bool) : Bool :=
  dolo || protestaEnDia.any (fun d => decide (d ≤ plazoDeProtesta r))

example : conservaLaAccion .averiaDeEquipaje (some 8) false = false ∧
    conservaLaAccion .averiaDeCarga (some 8) false = true ∧
    conservaLaAccion .averiaDeEquipaje none true = true := by decide

/-- Art. 1309: en transporte sucesivo el pasajero reclama solo contra quien operaba cuando ocurrió
el hecho, salvo que el primero "hubiere asumido la responsabilidad por todo el viaje". -/
def pasajeroPuedeDemandar (operabaEnElHecho esElPrimero asumioTodoElViaje : Bool) : Bool :=
  operabaEnElHecho || (esElPrimero && asumioTodoElViaje)

/-- Art. 1309: "el remitente podrá reclamar contra el primer transportador, y el destinatario que
tenga derecho a la entrega contra el último", y ambos contra el que operaba. -/
def cargaPuedeDemandar (esRemitente operabaEnElHecho esElPrimero esElUltimo : Bool) : Bool :=
  operabaEnElHecho || (if esRemitente then esElPrimero else esElUltimo)

/-- Art. 1310: la avería común "será soportada por la aeronave, el flete, la carga y el equipaje
registrado" en proporción a su valor. -/
def averiaComun (perdida : Centavos) (valores : List Centavos) : List Centavos :=
  repartir perdida valores

theorem averia_comun_no_excede (p : Centavos) (v : List Centavos) : (averiaComun p v).sum ≤ p :=
  repartir_sum_le p v

/-- Art. 1311: si explotador y transportador no son la misma persona, "ambos responderán
solidariamente".
Art. 1311: "En los casos en que explotador y transportador no sean una misma persona". -/
def respondeExplotadorOTransportador (esExplotador esTransportador : Bool) : Bool :=
  esExplotador || esTransportador

/-- Art. 1312: en el fletamento para transporte comercial las responsabilidades "recaerán
solidariamente sobre fletante y fletador". -/
def respondeEnFletamento (comercial esFletante esFletador : Bool) : Bool :=
  comercial && (esFletante || esFletador)

/-- Art. 1319: repite en los daños en la superficie que "recaerán solidariamente sobre fletante y
fletador" (I-4519). -/
def respondeEnFletamentoSuperficie (comercial esFletante esFletador : Bool) : Bool :=
  comercial && (esFletante || esFletador)

theorem art_1319_repite_el_1312 : respondeEnFletamentoSuperficie = respondeEnFletamento := rfl

/-! ## Arts. 1313 a 1318: daños a terceros en la superficie -/

/-- Art. 1313: no hay reparación "si dicho daños no es una consecuencia directa del acontecimiento
o si éste se debe al mero hecho del paso de la aeronave a través del espacio aéreo" observando los
reglamentos. -/
def reparaEnSuperficie (enVueloOCaida consecuenciaDirecta meroPasoReglamentario : Bool) : Bool :=
  enVueloOCaida && consecuenciaDirecta && !meroPasoReglamentario

/-- Art. 1315: quien se apodera ilícitamente de la aeronave responde "de manera ilimitada y
solidariamente". Art. 1316: quien fue privado del uso "por acto de autoridad pública" no está
obligado por los daños de ese período. -/
def obligado (privadoPorAutoridad apoderamientoIlicito : Bool) : Bool :=
  apoderamientoIlicito || !privadoPorAutoridad

/-- Art. 1318: los daños a personas se indemnizan "con preferencia hasta cubrir la mitad del total
de las indemnizaciones a distribuirse"; el remanente "se prorrateará entre las indemnizaciones
relativas a daños sufridos por los bienes". La mitad
rige "En los casos de concurrencia de daños a personas y bienes". Total para personas y total para
bienes. -/
def distribuir (fondo personas bienes : Centavos) : Centavos × Centavos :=
  if personas + bienes ≤ fondo then (personas, bienes)
  else if bienes = 0 then (min personas fondo, 0)
  else
    let aPersonas := min personas (fondo / 2)
    (aPersonas, min bienes (fondo - aPersonas))

theorem no_se_reparte_mas_que_el_fondo (f p b : Centavos) :
    (distribuir f p b).1 + (distribuir f p b).2 ≤ f := by
  unfold distribuir
  split
  · assumption
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_trans
      (Nat.add_le_add_left (Nat.min_le_right _ _) _)
      (Nat.le_of_eq (Nat.add_sub_cancel' (Nat.le_trans (Nat.min_le_right _ _)
        (Nat.div_le_self _ _))))

/-- Fondo de US$ 100, personas US$ 80, bienes US$ 90: US$ 50 a cada grupo. -/
example : distribuir (usd 100) (usd 80) (usd 90) = (usd 50, usd 50) := by decide

/-! ## Arts. 1320 a 1328: abordaje aéreo -/

/-- Art. 1320: es abordaje la colisión en vuelo y el daño de una aeronave en vuelo a otra "aunque
no haya colisión".
Art. 1320: "Se entiende por abordaje aéreo toda colisión entre dos o más aeronaves en vuelo." -/
def esAbordaje (ambasEnVuelo colision danoDeUnaAOtra : Bool) : Bool :=
  ambasEnVuelo && (colision || danoDeUnaAOtra)

/-- Art. 1321: con culpa de una, responde su explotador; "Cesa la responsabilidad cuando exista
caso fortuito o de fuerza mayor, siempre que se pruebe la debida diligencia." -/
def respondeElCulpable (culpa fuerzaMayor diligenciaProbada : Bool) : Bool :=
  culpa && !(fuerzaMayor && diligenciaProbada)

/-- Art. 1322: con culpa de ambas, "proporcional a la gravedad de la culpa"; si no se determina el
grado, "de acuerdo con el valor actual de cada aeronave". Parte de la primera. -/
def parteDeLaPrimera (dano : Centavos) (grados : Option (Nat × Nat))
    (valorA valorB : Centavos) : Centavos :=
  match grados with
  | some (a, b) => dano * a / (a + b)
  | none => dano * valorA / (valorA + valorB)

example : parteDeLaPrimera (usd 100) (some (3, 1)) 0 0 = usd 75 ∧
    parteDeLaPrimera (usd 100) none (usd 1000) (usd 4000) = usd 20 := by decide

/-- Art. 1323 y Art. 1325: el que pagó de más puede "repetir contra el coautor"; el explotador
inocente repite todo lo que pagó por la solidaridad. Art. 1326: en caso fortuito, quien haya pagado
"una suma mayor de la que le corresponde" repite el excedente.
Art. 1325: "el explotador de la aeronave inocente tiene derecho a repetir el importe de las
indemnizaciones". -/
def repeticion (pagado cuotaPropia : Centavos) : Centavos := pagado - cuotaPropia

theorem el_inocente_repite_todo (p : Centavos) : repeticion p 0 = p := Nat.sub_zero p

/-- Art. 1324: en daños en la superficie por abordaje, los explotadores "responderán solidariamente
a las víctimas", en los límites de la autoridad, que se pierden con dolo o temeridad (Art. 1328). -/
def cobroDeLaVictima (dano limite : Centavos) (pierdeLimites : Bool) : Centavos :=
  if pierdeLimites then dano else min dano limite

/-- Art. 1327: las responsabilidades son del explotador; si no inscribió su nombre, se extienden
"al propietario las referidas responsabilidades como codeudor solidario". -/
def respondeElPropietario (explotadorInscrito propietarioEsExplotador : Bool) : Bool :=
  propietarioEsExplotador || !explotadorInscrito

/-- Art. 1328: el explotador pierde límites y exclusiones por "su dolo o del dolo de las personas
que se hallan bajo su dependencia", y "Los hechos temerarios son asimilables al dolo". -/
def pierdeLosLimites (doloPropio doloDeDependientesEnFunciones temeridad : Bool) : Bool :=
  doloPropio || doloDeDependientesEnFunciones || temeridad

end LeyesEcuador.CodigoComercio.ResponsabilidadAerea
