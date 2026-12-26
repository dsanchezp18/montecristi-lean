import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.PoderDeMercado.MercadoInfracciones

/-!
# Multas (LORCPM, Arts. 79, 80, 85 y 87)

Autor: Daniel Sánchez

La multa tiene un techo del 8, 10 o 12 por ciento del volumen de negocios del año anterior. Si ese
volumen no se puede delimitar, rigen rangos en remuneraciones básicas unificadas. Hay dos salidas del
techo: la reincidencia y los beneficios que lo superan. Aparte van la multa a los directivos, la de
no dar información y la coercitiva, que es diaria.

Los montos van en centavos. La remuneración básica unificada es un dato; los ejemplos usan la de
2026 de `Acuerdos/SalarioBasico.lean`.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

/-! ## Art. 79: techos y rangos -/

/-- Art. 79: "a. Las infracciones leves con multa de hasta el 8% del volumen de negocios total de la
empresa u operador económico infractor en el ejercicio inmediatamente anterior al de la imposición
de la multa." Las graves, "con multa de hasta el 10% del volumen de negocios total"; las muy graves,
"con multa de hasta el 12% del volumen de negocios total". -/
def porcentajeMaximo : Gravedad → Nat
  | .leve => 8
  | .grave => 10
  | .muyGrave => 12

/-- El techo en centavos, redondeado hacia abajo (I-01): nunca pasa del porcentaje de la ley. -/
def topePorVolumen (g : Gravedad) (volumen : Nat) : Nat := porcentaje (porcentajeMaximo g) volumen

/-- El techo sube con la gravedad. -/
theorem tope_sube_con_la_gravedad (v : Nat) :
    topePorVolumen .leve v ≤ topePorVolumen .grave v ∧
      topePorVolumen .grave v ≤ topePorVolumen .muyGrave v := by
  constructor
  · show v * 8 / 100 ≤ v * 10 / 100
    omega
  · show v * 10 / 100 ≤ v * 12 / 100
    omega

/-- Art. 79: si no es posible delimitar el volumen de negocios, "1. Las infracciones leves con multa
entre 50 a 2.000 Remuneraciones Básicas Unificadas." "2. Las infracciones graves con multa entre
2.001 a 40.000 Remuneraciones Básicas Unificadas." "3. Las infracciones muy graves con multa de más
de 40.000 Remuneraciones Básicas Unificadas." El tercer rango no tiene techo. -/
def minimoEnRBU (g : Gravedad) (rbu multa : Nat) : Bool :=
  match g with
  | .leve => decide (50 * rbu ≤ multa)
  | .grave => decide (2001 * rbu ≤ multa)
  | .muyGrave => decide (40000 * rbu < multa)

/-- Art. 79: el mayor monto del rango en remuneraciones; `none` para las muy graves. -/
def maximoEnRBU (g : Gravedad) (rbu : Nat) : Option Nat :=
  match g with
  | .leve => some (2000 * rbu)
  | .grave => some (40000 * rbu)
  | .muyGrave => none

/-- Los datos de una sanción. `rbu` es la remuneración vigente al imponer la multa (I-3025). -/
structure CasoDeMulta where
  gravedad : Gravedad
  /-- Volumen de negocios del ejercicio anterior; `none` si no se puede delimitar. -/
  volumen : Option Nat
  rbu : Nat
  /-- Beneficios obtenidos como resultado de la conducta. -/
  beneficio : Nat
  /-- Sanción precedente, si el infractor es reincidente. -/
  precedente : Option Nat
  deriving DecidableEq, Repr

/-- Art. 79: el umbral con que se comparan los beneficios, los porcentajes "o a los montos previstos
en los números 1, 2 y 3 de este artículo". En las muy graves sin volumen delimitado el único monto
que da el número 3 es 40.000 remuneraciones (I-3026). -/
def umbralDeBeneficios (c : CasoDeMulta) : Nat :=
  match c.volumen, c.gravedad with
  | some v, g => topePorVolumen g v
  | none, .leve => 2000 * c.rbu
  | none, _ => 40000 * c.rbu

/-- Art. 79: por reincidencia, "la sanción aplicable no deberá ser menor que la sanción
precedente." -/
def cubreLaPrecedente (c : CasoDeMulta) (multa : Nat) : Bool :=
  decide (c.precedente.getD 0 ≤ multa)

/-- El rango en remuneraciones. En la reincidencia el techo sube, si hace falta, hasta la sanción
precedente (I-3027). -/
def dentroDelRangoEnRBU (c : CasoDeMulta) (multa : Nat) : Bool :=
  minimoEnRBU c.gravedad c.rbu multa &&
    match maximoEnRBU c.gravedad c.rbu with
    | none => true
    | some m => decide (multa ≤ max m (c.precedente.getD 0))

/-- Art. 79: qué multas caben.

* Regla general: el techo por volumen o el rango en remuneraciones.
* Reincidencia: "los umbrales del 8%, 10% y 12% del volumen de negocios total del infractor", "no
  serán aplicables."
* Beneficios "superiores a los umbrales": "sancionará al infractor con un monto idéntico al de dichos
  beneficios, sin perjuicio de su facultad para sancionar la reincidencia establecida en el inciso
  precedente." Con reincidencia, los beneficios son entonces un mínimo (I-3027). -/
def multaAdmisible (c : CasoDeMulta) (multa : Nat) : Bool :=
  if umbralDeBeneficios c < c.beneficio then
    if c.precedente.isSome then decide (c.beneficio ≤ multa) && cubreLaPrecedente c multa
    else multa == c.beneficio
  else cubreLaPrecedente c multa &&
    match c.volumen with
    | some v => c.precedente.isSome || decide (multa ≤ topePorVolumen c.gravedad v)
    | none => dentroDelRangoEnRBU c multa

/-- Una empresa con US$ 10.000.000 de volumen: una infracción grave llega a US$ 1.000.000; un centavo
más ya no cabe. -/
example :
    let c : CasoDeMulta := ⟨.grave, some (usd 10000000), usd 482, 0, none⟩
    multaAdmisible c (usd 1000000) = true ∧ multaAdmisible c (usd 1000000 + 1) = false := by decide

/-- Si los beneficios superan el umbral, ninguna multa admisible queda por debajo de ellos. -/
theorem beneficio_sobre_el_umbral_se_recupera (c : CasoDeMulta) (m : Nat)
    (hb : umbralDeBeneficios c < c.beneficio) (h : multaAdmisible c m = true) :
    c.beneficio ≤ m := by
  simp only [multaAdmisible, hb, ite_true] at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · simp only [beq_iff_eq] at h
    omega

/-- Por debajo del umbral la ley no obliga a cubrir los beneficios: con US$ 10.000.000 de volumen y
US$ 900.000 ganados con una infracción grave, cabe una multa de US$ 100.000. -/
example :
    multaAdmisible ⟨.grave, some (usd 10000000), usd 482, usd 900000, none⟩ (usd 100000) = true := by
  decide

/-- Al reincidente nunca le toca una multa menor que la anterior. -/
theorem reincidente_no_paga_menos (c : CasoDeMulta) (m p : Nat) (hp : c.precedente = some p)
    (h : multaAdmisible c m = true) : p ≤ m := by
  unfold multaAdmisible at h
  split at h
  · simp only [hp, Option.isSome_some, ite_true, Bool.and_eq_true, cubreLaPrecedente,
      Option.getD_some, decide_eq_true_eq] at h
    exact h.2
  · simp only [Bool.and_eq_true, cubreLaPrecedente, hp, Option.getD_some, decide_eq_true_eq] at h
    exact h.1

/-- Con volumen delimitado, la reincidencia quita el techo: cabe toda multa que cubra la anterior y
los beneficios. -/
theorem reincidencia_sin_techo (g : Gravedad) (v r b p m : Nat) (hp : p ≤ m) (hb : b ≤ m) :
    multaAdmisible ⟨g, some v, r, b, some p⟩ m = true := by
  simp only [multaAdmisible, cubreLaPrecedente, Option.isSome_some, ite_true, Option.getD_some,
    Bool.true_or, Bool.and_true]
  split <;> simp [hp, hb]

/-- Las reglas nunca se contradicen: siempre hay al menos una multa que las cumple todas. -/
theorem siempre_hay_multa_admisible (c : CasoDeMulta) : ∃ m, multaAdmisible c m = true := by
  obtain ⟨g, v, r, b, p⟩ := c
  by_cases hb : umbralDeBeneficios ⟨g, v, r, b, p⟩ < b
  · refine ⟨max b (p.getD 0), ?_⟩
    cases p with
    | none => simp [multaAdmisible, hb]
    | some p =>
      simp only [multaAdmisible, hb, ite_true, Option.isSome_some, cubreLaPrecedente,
        Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
      omega
  · cases v with
    | some v =>
      refine ⟨p.getD 0, ?_⟩
      cases p <;> simp [multaAdmisible, hb, cubreLaPrecedente]
    | none =>
      refine ⟨max (match g with
        | .leve => 50 * r
        | .grave => 2001 * r
        | .muyGrave => 40000 * r + 1) (p.getD 0), ?_⟩
      cases g <;>
        simp only [multaAdmisible, hb, ite_false, cubreLaPrecedente, dentroDelRangoEnRBU,
          minimoEnRBU, maximoEnRBU, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] <;>
        omega

/-- En 2026 una infracción muy grave de quien no tiene volumen delimitado cuesta más de
US$ 19.280.000. Si la misma empresa declara US$ 1.000.000 de ventas, lo máximo es US$ 120.000. -/
example :
    Acuerdos.salarioBasico 2026 = some (usd 482) ∧
      multaAdmisible ⟨.muyGrave, none, usd 482, 0, none⟩ (usd 19280000) = false ∧
      multaAdmisible ⟨.muyGrave, none, usd 482, 0, none⟩ (usd 19280000 + 1) = true ∧
      topePorVolumen .muyGrave (usd 1000000) = usd 120000 := by decide

/-- Entre el rango de las leves y el de las graves queda un hueco: ninguna de las dos admite 2.000,5
remuneraciones. -/
example :
    let multa := 2000 * usd 482 + usd 241
    multaAdmisible ⟨.leve, none, usd 482, 0, none⟩ multa = false ∧
      multaAdmisible ⟨.grave, none, usd 482, 0, none⟩ multa = false := by decide

/-! ## Art. 79: directivos e información -/

/-- Participación de un representante o directivo en la decisión. -/
structure Directivo where
  intervino : Bool
  /-- Forma parte de un órgano colegiado de administración. -/
  enOrganoColegiado : Bool
  asistio : Bool
  votoEnContraOSalvoElVoto : Bool
  deriving DecidableEq, Repr

/-- Art. 79: "cuando el infractor sea una persona jurídica y haya incurrido en infracciones muy
graves, se podrá imponer una multa de hasta 500 Remuneraciones Básicas Unificadas a cada uno de sus
representantes legales o a las personas que integran los órganos directivos que hayan intervenido en
el acuerdo o decisión". Quedan excluidas las personas que, "formando parte de los órganos colegiados de
administración, no hubieran asistido a las reuniones o hubieran votado en contra o salvado su voto." El
representante que decide solo no tiene esa salida. -/
def multaADirectivo (infractorPersonaJuridica : Bool) (g : Gravedad) (d : Directivo)
    (rbu multa : Nat) : Bool :=
  infractorPersonaJuridica && g == .muyGrave && d.intervino &&
    !(d.enOrganoColegiado && (!d.asistio || d.votoEnContraOSalvoElVoto)) && decide (multa ≤ 500 * rbu)

/-- En 2026 el máximo es de US$ 241.000 por persona, y quien votó en contra no paga. -/
example : multaADirectivo true .muyGrave ⟨true, true, true, false⟩ (usd 482) (usd 241000) = true ∧
    multaADirectivo true .muyGrave ⟨true, true, true, false⟩ (usd 482) (usd 241000 + 1) = false ∧
    multaADirectivo true .muyGrave ⟨true, true, true, true⟩ (usd 482) (usd 1000) = false ∧
    multaADirectivo true .grave ⟨true, true, true, false⟩ (usd 482) (usd 1000) = false := by decide

/-- El gerente único que firmó el acuerdo sin reunión alguna puede ser multado; el director que faltó a
la reunión, no. -/
example : multaADirectivo true .muyGrave ⟨true, false, false, false⟩ (usd 482) (usd 1000) = true ∧
    multaADirectivo true .muyGrave ⟨true, true, false, false⟩ (usd 482) (usd 1000) = false := by decide

/-- Art. 79: quien no diere la información requerida "o hubiere suministrado información incompleta o
incorrecta, será sancionado con una multa de hasta 500 Remuneraciones Básicas Unificadas por
ocasión." -/
def multasPorInformacion (rbu : Nat) (multas : List Nat) : Bool :=
  multas.all (fun m => decide (m ≤ 500 * rbu))

/-- El techo es por ocasión: dos negativas pueden costar dos veces el máximo. -/
example : multasPorInformacion (usd 482) [usd 241000, usd 241000] = true ∧
    multasPorInformacion (usd 482) [usd 482000] = false := by decide

/-- Art. 79: se podrá ordenar "desinvertir, dividir o escindir en los casos en los que determine que
es el único camino para restablecer la competencia." Si una multa u otra medida bastan, no cabe. -/
def cabeDesinversion (otraMedidaRestableceLaCompetencia : Bool) : Bool :=
  !otraMedidaRestableceLaCompetencia

/-! ## Art. 80: criterios -/

/-- Art. 80: criterios de graduación. -/
inductive Criterio where
  /-- "La dimensión y características del mercado afectado por la infracción." -/
  | mercadoAfectado
  /-- "La cuota de mercado del operador u operadores económicos responsables." -/
  | cuotaDeMercado
  /-- "El alcance de la infracción." -/
  | alcance
  /-- "La duración de la infracción." -/
  | duracion
  /-- El efecto sobre consumidores, usuarios y otros operadores. -/
  | efecto
  /-- "Los beneficios obtenidos como consecuencia de la infracción." -/
  | beneficios
  /-- Las circunstancias agravantes y atenuantes. -/
  | agravantesYAtenuantes
  deriving DecidableEq, Repr

/-- Art. 80: los siete criterios que la multa por una conducta anticompetitiva atiende "entre
otros". -/
def criteriosDeLaMulta : List Criterio :=
  [.mercadoAfectado, .cuotaDeMercado, .alcance, .duracion, .efecto, .beneficios,
    .agravantesYAtenuantes]

/-- Art. 80: "El importe de las sanciones para el cometimiento de conductas anticompetitivas se
fijará atendiendo, entre otros, a los siguientes criterios". Y "No será obligatoria la atención de
los criterios precedentes en la fijación del importe de sanciones que se impusieren en los
procedimientos administrativos sancionadores que no se deriven del presunto cometimiento de
conductas anticompetitivas." -/
def motivacionDeLaMulta (porConductaAnticompetitiva : Bool) (considerados : List Criterio) : Bool :=
  !porConductaAnticompetitiva || criteriosDeLaMulta.all (considerados.contains ·)

/-- Quién fija la metodología de cálculo. -/
inductive AutorDeLaMetodologia where
  | juntaDeRegulacion
  | superintendencia
  deriving DecidableEq, Repr

/-- Art. 80, texto del R.O.-7S. 333 (24-VII-2026): "La Junta de Regulación podrá desarrollar
metodologías de cálculo basadas en estos criterios." Y, para las demás infracciones, "La Junta de
Regulación establecerá la metodología para su cálculo." El texto anulado por la sentencia
43-24-IN/26 daba esa tarea a la Superintendencia, y la copia de Lexis todavía lo imprime. -/
def autorDeLaMetodologia : AutorDeLaMetodologia := .juntaDeRegulacion

/-- Olvidar la duración de un cartel deja la multa sin motivar; en una obstrucción a la inspección
los criterios no son obligatorios. -/
example : motivacionDeLaMulta true [.mercadoAfectado, .cuotaDeMercado, .alcance, .efecto,
      .beneficios, .agravantesYAtenuantes] = false ∧
    motivacionDeLaMulta false [] = true := by decide

/-! ## Art. 85: multas coercitivas -/

/-- Art. 85: "independientemente de las multas sancionadoras", se puede imponer, "previo
requerimiento del cumplimiento", una multa "de hasta 200 (doscientos) Remuneraciones Básicas
Unificadas al día" para obligar a cumplir. `diaria` es la multa por día. -/
def multaCoercitivaAdmisible (huboRequerimiento : Bool) (rbu diaria : Nat) : Bool :=
  huboRequerimiento && decide (diaria ≤ 200 * rbu)

/-- Total acumulado tras varios días de incumplimiento. La ley no le pone techo (I-3028). -/
def totalCoercitiva (diaria dias : Nat) : Nat := diaria * dias

/-- En 2026 el máximo diario es de US$ 96.400, y once días cuestan más de un millón de dólares. -/
example : multaCoercitivaAdmisible true (usd 482) (usd 96400) = true ∧
    multaCoercitivaAdmisible true (usd 482) (usd 96400 + 1) = false ∧
    multaCoercitivaAdmisible false (usd 482) (usd 100) = false ∧
    totalCoercitiva (usd 96400) 11 = usd 1060400 := by decide

/-- El acumulado respeta siempre el techo diario multiplicado por los días. -/
theorem coercitiva_acumulada (req : Bool) (rbu diaria dias : Nat)
    (h : multaCoercitivaAdmisible req rbu diaria = true) :
    totalCoercitiva diaria dias ≤ 200 * rbu * dias := by
  simp only [multaCoercitivaAdmisible, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.mul_le_mul_right dias h.2

/-! ## Art. 87: publicidad -/

/-- Art. 87: se publican "las sanciones en firme impuestas en aplicación de esta Ley, su cuantía, el
nombre de los sujetos infractores y la infracción cometida." La sanción recurrida todavía no se
publica por este artículo. -/
def seDebePublicar (sancionImpuesta enFirme : Bool) : Bool := sancionImpuesta && enFirme

end LeyesEcuador.PoderDeMercado
