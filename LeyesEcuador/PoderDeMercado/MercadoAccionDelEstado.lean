import LeyesEcuador.COGEP.Terminos

/-!
# Restricciones y ayudas del Estado (LORCPM, Arts. 28, 29, 30, 31, 32, 34 y 52)

Autor: Daniel Sánchez

El Estado puede restringir la competencia y dar ayudas, con límites. Las restricciones las dicta la
Junta de Regulación en cinco casos y, desde la sentencia 53-11-IN/21, solo si son excepcionales,
proporcionales y con estudios técnicos. Las ayudas públicas se notifican y se evalúan, salvo tres
excepciones y las menores al monto que fije la Junta.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

open COGEP (Calendario semanaHabil enTermino)

/-! ## Art. 28: restricciones a la competencia -/

/-- Casos del Art. 28 en que cabe una restricción. -/
inductive CasoDeRestriccion where
  /-- 1. "Para el desarrollo de un monopolio estatal en favor del interés público". -/
  | monopolioEstatal
  /-- 2. "Para el desarrollo de sectores estratégicos". -/
  | sectoresEstrategicos
  /-- 3. "Para la prestación de servicios públicos". -/
  | serviciosPublicos
  /-- 4. "Para el desarrollo tecnológico e industrial de la economía nacional". -/
  | desarrolloTecnologico
  /-- 5. "Para la implementación de iniciativas de acción afirmativa a favor de la economía popular
  y solidaria." -/
  | economiaPopular
  deriving DecidableEq, Repr

/-- Una restricción a la competencia dictada por el Estado. `caso` es `none` si no cae en ninguno de
los cinco numerales. -/
structure Restriccion where
  caso : Option CasoDeRestriccion
  /-- La dicta la Junta de Regulación con resolución motivada. -/
  resolucionMotivadaDeLaJunta : Bool
  interesPublico : Bool
  /-- "beneficios específicos, concretos y significativos para la satisfacción del interés
  general". -/
  beneficiosConcretos : Bool
  incrementaLaEficiencia : Bool
  beneficiaALosConsumidores : Bool
  /-- Exigencias de la sentencia 53-11-IN/21. -/
  excepcional : Bool
  proporcional : Bool
  buscaElEjercicioDeDerechos : Bool
  estudiosTecnicosDelEstado : Bool
  transparenciaYParticipacion : Bool
  deriving DecidableEq, Repr

/-- Art. 28: "Será admisible el establecimiento de restricciones a la competencia mediante
resolución motivada de la Junta de Regulación, por razones de interés público, en cualquier sector
de la economía nacional", en los cinco casos. "Procederá el establecimiento de restricciones a la
competencia cuando se generen beneficios específicos, concretos y significativos para la
satisfacción del interés general, en el ámbito o industria en la que se establezcan, se incremente
la eficiencia y se generen beneficios a favor de los consumidores o usuarios". -/
def cumpleElArt28 (r : Restriccion) : Bool :=
  r.caso.isSome && r.resolucionMotivadaDeLaJunta && r.interesPublico && r.beneficiosConcretos &&
    r.incrementaLaEficiencia && r.beneficiaALosConsumidores

/-- Art. 28, según la sentencia 53-11-IN/21: las restricciones "deben tratarse de medidas
excepcionales y proporcionales que respondan al interés público y que busquen el ejercicio concreto
y real de los derechos reconocidos en la Constitución", y la resolución "debe contar con estudios
técnicos realizados por entidades estatales dentro del ámbito de su competencia y en observancia de
los principios de transparencia y participación ciudadana." Se suman a las de la ley (I-3010). -/
def cumpleLaSentencia53 (r : Restriccion) : Bool :=
  r.excepcional && r.proporcional && r.interesPublico && r.buscaElEjercicioDeDerechos &&
    r.estudiosTecnicosDelEstado && r.transparenciaYParticipacion

/-- La restricción que cabe hoy: la de la ley, interpretada por la Corte. -/
def restriccionAdmisible (r : Restriccion) : Bool := cumpleElArt28 r && cumpleLaSentencia53 r

/-- Una restricción que cumple el texto de la ley pero no tiene estudios técnicos no cabe desde la
sentencia. -/
theorem sin_estudios_no_cabe (r : Restriccion) (h : r.estudiosTecnicosDelEstado = false) :
    restriccionAdmisible r = false := by
  simp [restriccionAdmisible, cumpleLaSentencia53, h]

example :
    let r : Restriccion := ⟨some .serviciosPublicos, true, true, true, true, true, true, true, true,
      false, true⟩
    cumpleElArt28 r = true ∧ restriccionAdmisible r = false := by decide

/-- Art. 28, según la sentencia 53-11-IN/21: "en el caso de encontrarse situaciones contrarias al
comercio justo y la libre competencia en igualdad de condiciones que atenten a tales fines, la Junta
de Regulación deberá dejar sin efecto dicha restricción". -/
def debeDejarseSinEfecto (contrariaAlComercioJustoYLaCompetencia atentaALosFines : Bool) : Bool :=
  contrariaAlComercioJustoYLaCompetencia && atentaALosFines

/-- Art. 52: la Superintendencia "podrá suspender o dejar sin efecto las restricciones al régimen de
competencia previstas en el artículo 28, de conformidad con lo previsto en esta Ley, previo el
trámite del respectivo expediente". Pero "en ningún caso pondrá en riesgo o afectará las condiciones
productivas que garantizan la soberanía alimentaria basada en las pequeñas y medianas unidades
productivas y de la economía popular y solidaria, ni tampoco la soberanía energética." -/
def puedeSuspenderLaRestriccion (expedienteTramitado afectaSoberaniaAlimentaria
    afectaSoberaniaEnergetica : Bool) : Bool :=
  expedienteTramitado && !afectaSoberaniaAlimentaria && !afectaSoberaniaEnergetica

/-! ## Arts. 29 y 34: ayudas públicas que se evalúan -/

/-- Una ayuda pública. -/
structure Ayuda where
  monto : Nat
  conRecursosPublicos : Bool
  /-- Falsea o amenaza falsear la competencia. -/
  falseaLaCompetencia : Bool
  /-- Favorece a determinados operadores o actividades. -/
  favoreceADeterminados : Bool
  /-- Es una ayuda social a un sector de consumidores. -/
  socialAConsumidores : Bool
  /-- Discrimina según quién provea los bienes o servicios. -/
  discriminaPorProveedor : Bool
  /-- Garantiza derechos de grupos de atención prioritaria o es acción afirmativa. -/
  atencionPrioritaria : Bool
  /-- Repara daños de fenómenos naturales, pandemias, seguridad u otros hechos excepcionales. -/
  reparaHechoExcepcional : Bool
  deriving DecidableEq, Repr

/-- Art. 29: se exceptúan "Las ayudas de carácter social concedidas a un sector de consumidores,
siempre que se otorguen sin discriminaciones basadas en quién provea los bienes y servicios que se
puedan adquirir con dichas ayudas"; "Las ayudas destinadas a la garantía de derechos para personas o
grupos de atención prioritaria, o que de acuerdo con la Constitución requieran de medidas de acción
afirmativa"; y "Las ayudas destinadas a reparar los perjuicios ocasionados por fenómenos naturales,
endémicos, pandémicos, o razones de seguridad o por otros acontecimientos de carácter
excepcional." -/
def ayudaExceptuada (a : Ayuda) : Bool :=
  (a.socialAConsumidores && !a.discriminaPorProveedor) || a.atencionPrioritaria ||
    a.reparaHechoExcepcional

/-- Art. 29: se evalúan las ayudas "otorgadas por el Estado mediante la utilización de recursos
públicos, bajo cualquier forma, que falseen o amenacen falsear la competencia, favoreciendo a
determinados operadores económicos o actividades económicas." Art. 34: las condiciones y el
procedimiento "no se aplicarán a las ayudas públicas inferiores al monto que establezca la Junta de
Regulación." El monto es un dato.

El segundo inciso del Art. 29 trae una lista de siete casos, a) a g), que también "Serán sujetas a
evaluación": ayudas a regiones, a proyectos estratégicos, a la producción de alimentos, a la cultura y
otras. Se lee que la lista ilustra la cláusula general y no la limita (I-3031). -/
def ayudaSeEvalua (montoDeLaJunta : Nat) (a : Ayuda) : Bool :=
  a.conRecursosPublicos && a.falseaLaCompetencia && a.favoreceADeterminados && !ayudaExceptuada a &&
    decide (montoDeLaJunta ≤ a.monto)

/-- Un bono social que solo se puede gastar en una cadena de tiendas sí se evalúa; el que se gasta
donde se quiera, no. -/
example :
    ayudaSeEvalua 100 ⟨500, true, true, true, true, true, false, false⟩ = true ∧
      ayudaSeEvalua 100 ⟨500, true, true, true, true, false, false, false⟩ = false := by decide

/-- La ayuda igual al monto se evalúa: solo quedan fuera las "inferiores". -/
example : ayudaSeEvalua 500 ⟨500, true, true, true, false, false, false, false⟩ = true ∧
    ayudaSeEvalua 501 ⟨500, true, true, true, false, false, false, false⟩ = false := by decide

/-! ## Arts. 30 y 31: notificación y evaluación -/

/-- Art. 30: las ayudas "serán notificadas por las entidades públicas que otorgaron dichas ayudas, a
la Superintendencia de Competencia Económica en el término de quince días de haber sido otorgadas o
establecidas". La que no se evalúa no se notifica (I-3011). -/
def ayudaNotificadaEnRegla (cal : Calendario) (montoDeLaJunta : Nat) (a : Ayuda)
    (otorgada : Nat) (notificada : Option Nat) : Bool :=
  !ayudaSeEvalua montoDeLaJunta a ||
    match notificada with
    | none => false
    | some dia => enTermino cal 15 otorgada dia

/-- Ayuda otorgada un lunes (día 0): el lunes de la cuarta semana (día 21) es el último día. -/
example :
    let a : Ayuda := ⟨500, true, true, true, false, false, false, false⟩
    ayudaNotificadaEnRegla (semanaHabil []) 100 a 0 (some 21) = true ∧
      ayudaNotificadaEnRegla (semanaHabil []) 100 a 0 (some 22) = false ∧
      ayudaNotificadaEnRegla (semanaHabil []) 100 a 0 none = false := by decide

/-- La ayuda notificada el mismo día en que se otorga está en regla. -/
example : ayudaNotificadaEnRegla (semanaHabil [])
    100 ⟨500, true, true, true, false, false, false, false⟩ 0 (some 0) = true := by decide

/-- Art. 31: si la ayuda "no cumple con el fin para el cual se otorgó, o se aplica de manera abusiva
o es contraria al objeto de esta Ley, mediante informe motivado, instará y promoverá su supresión o
modificación dentro del plazo que determine." La Superintendencia insta: la ley no le da el poder de
suprimir la ayuda. -/
def instaLaSupresion (cumpleSuFin abusiva contrariaAlObjeto : Bool) : Bool :=
  !cumpleSuFin || abusiva || contrariaAlObjeto

/-! ## Art. 32: políticas de precios -/

/-- Art. 32: "Corresponde a la Función Ejecutiva, de modo excepcional y temporal, mediante Decreto
Ejecutivo, la definición de políticas de precios necesarias para beneficio del consumo popular, así
como para la protección de la producción nacional y la sostenibilidad de la misma." -/
def politicaDePreciosValida (excepcional temporal porDecretoEjecutivo consumoPopular
    produccionNacional : Bool) : Bool :=
  excepcional && temporal && porDecretoEjecutivo && (consumoPopular || produccionNacional)

/-- Un control de precios sin fecha de término no cabe en el Art. 32. -/
theorem precios_permanentes_no_caben (e d c p : Bool) :
    politicaDePreciosValida e false d c p = false := by
  simp [politicaDePreciosValida]

/-- Art. 32: si la política "se ha aplicado de manera abusiva o que el efecto es pernicioso en
términos agregados", la Superintendencia procede según el inciso segundo del Art. 31. -/
def instaLaRevisionDePrecios (abusiva perniciosaEnTerminosAgregados : Bool) : Bool :=
  abusiva || perniciosaEnTerminosAgregados

end LeyesEcuador.PoderDeMercado
