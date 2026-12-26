import LeyesEcuador.CodigoCivil.CivilFamilia
import LeyesEcuador.CodigoCivil.Parentesco
import LeyesEcuador.Ninez.ConaPrincipios

/-!
# Adopción: quién adopta y a quién (Código de la Niñez y Adolescencia, Arts. 152 a 163)

Autor: Daniel Sánchez

Edad del adoptado y sus excepciones (Art. 157), requisitos de los adoptantes (Arts. 153 y 159),
consentimientos (Art. 161), hermanos (Art. 156), adopción por el tutor (Art. 160) y adopciones
prohibidas (Art. 163), con las reformas de la Ley para la Agilización de la Adopción (14 de agosto
de 2026).

El archivo `CodigoCivil/CivilFamilia.lean` ya aplicaba en paráfrasis los Arts. 152, 157, 159 y 161
(I-1542). Aquí se citan y Lean prueba que las dos versiones dan lo mismo cuando la unión de la
pareja se cuenta en meses completos. Se separan en un borde: treinta y seis meses y un día son "más
de tres años" en este archivo y no en aquel.
-/

namespace LeyesEcuador.Ninez

open CodigoCivil (Consanguinidad)
open CodigoCivil.Familia

/-! ## Art. 157: edad del adoptado -/

/-- Desde cuándo vivió la persona en el hogar del candidato. -/
inductive Integracion where
  | nunca
  | desdeSuNinez
  | desdeSuAdolescencia (meses : Nat)
  deriving Repr, DecidableEq

/-- Vínculo de la persona con el candidato a adoptante. -/
structure VinculoPrevio where
  parentesco : Option Consanguinidad := none
  mesesDeAcogimientoFamiliar : Nat := 0
  integracion : Integracion := .nunca
  /-- Hijo del cónyuge o conviviente del candidato. -/
  esHijoDeLaPareja : Bool := false
  deriving Repr, DecidableEq

/-- Art. 157: se admite la adopción de adultos, letra a), con "una relación de parentesco dentro del
quinto grado de consanguinidad"; letra b), "Cuando han estado integradas al hogar del candidato a
adoptante en acogimiento familiar por un período no inferior a dos años"; letra c), "Cuando han
estado integradas al hogar del candidato desde su niñez, o desde su adolescencia por un período no
inferior a cuatro años"; y, letra d), "Cuando se trata de adoptar al hijo del cónyuge."

La letra d) se extiende al hijo del conviviente, porque el Art. 68 de la Constitución da a la unión
de hecho los derechos del matrimonio (I-1919). -/
def excepcionParaAdultos (v : VinculoPrevio) : Bool :=
  (match v.parentesco with
    | some c => decide (c.grado ≤ 5)
    | none => false) ||
  decide (24 ≤ v.mesesDeAcogimientoFamiliar) ||
  (match v.integracion with
    | .nunca => false
    | .desdeSuNinez => true
    | .desdeSuAdolescencia m => decide (48 ≤ m)) ||
  v.esHijoDeLaPareja

/-- Art. 157: "Sólo pueden ser adoptadas personas menores de dieciocho años." Y: "En ningún caso se
podrá adoptar a personas mayores de veintiún años." Se lee veintiún años cumplidos (I-1901), igual
que en el Art. 314 del Código Civil. -/
def adoptablePorEdad (edad : Nat) (v : VinculoPrevio) : Bool :=
  decide (edad < 18) || (excepcionParaAdultos v && decide (edad < 21))

example : adoptablePorEdad 17 {} = true ∧ adoptablePorEdad 18 {} = false ∧
    adoptablePorEdad 20 { esHijoDeLaPareja := true } = true ∧
    adoptablePorEdad 21 { esHijoDeLaPareja := true } = false ∧
    adoptablePorEdad 19 { integracion := .desdeSuAdolescencia 47 } = false ∧
    adoptablePorEdad 19 { integracion := .desdeSuAdolescencia 48 } = true := by decide

/-- Nadie se adopta desde los veintiún años, tenga el vínculo que tenga. -/
theorem desde_veintiuno_nadie {e : Nat} (v : VinculoPrevio) (h : 21 ≤ e) :
    adoptablePorEdad e v = false := by
  have h1 : ¬ e < 18 := by omega
  have h2 : ¬ e < 21 := by omega
  simp [adoptablePorEdad, h1, h2]

/-! ## Art. 159: requisitos de los adoptantes -/

/-- Delito por el que hay una condena en los antecedentes. -/
inductive Antecedente where
  | contraLaIntegridadSexual
  | violenciaContraLaMujerOElNucleo
  /-- Otro delito, con la pena máxima que la ley le fija, en meses. No es la pena que recibió la
  persona condenada. -/
  | otro (penaMaximaDelDelito : Nat)
  deriving Repr, DecidableEq

/-- Art. 159, numeral 9: no registrar antecedentes por "delitos contra la integridad sexual y
reproductiva, delitos de violencia contra la mujer o miembros del núcleo familiar, y otros delitos
sancionados con pena privativa de libertad superior a cinco años." Cuenta la pena máxima del delito
(I-1929). -/
def Antecedente.impide : Antecedente → Bool
  | .contraLaIntegridadSexual => true
  | .violenciaContraLaMujerOElNucleo => true
  | .otro m => decide (60 < m)

/-- Una persona candidata a adoptar, con los numerales del Art. 159 que se miran en cada una. -/
structure Candidato where
  edad : Nat
  domicilioValido : Bool := true
  legalmenteCapaz : Bool := true
  derechosPoliticos : Bool := true
  salud : Bool := true
  recursos : Bool := true
  antecedentes : List Antecedente := []
  deriving Repr

/-- Art. 159, numerales 1, 2, 3, 7, 8 y 9: "Ser legalmente capaces", "Estar en pleno ejercicio de
los derechos políticos", "Gozar de salud física y mental adecuada para cumplir con las
responsabilidades parentales", "Disponer de recursos económicos indispensables para garantizar al
adoptado la satisfacción de sus necesidades básicas" y no tener los antecedentes que impiden. -/
def Candidato.cumpleLoPersonal (c : Candidato) : Bool :=
  c.domicilioValido && c.legalmenteCapaz && c.derechosPoliticos && c.salud && c.recursos &&
    c.antecedentes.all (fun a => !a.impide)

/-- Quién adopta. -/
inductive Adoptantes where
  /-- Art. 153, numeral 4: "personas sin pareja heterosexuales". -/
  | unaPersona (c : Candidato) (heterosexual : Bool)
  /-- Con los meses y días de unión. -/
  | pareja (a b : Candidato) (distintoSexo : Bool) (meses dias : Nat)
  deriving Repr

/-- La edad que cuenta: en una pareja, la del más joven. -/
def Adoptantes.edadQueCuenta : Adoptantes → Nat
  | .unaPersona c _ => c.edad
  | .pareja a b _ _ _ => min a.edad b.edad

/-- Art. 159, numeral 5: "Tener una diferencia de edad no menor de catorce ni mayor de cuarenta y
cinco años con el adoptado. La diferencia mínima se reducirá a diez años cuando se trate de adoptar
al hijo del cónyuge o conviviente, en los casos de unión de hecho que cumpla con los requisitos
legales. Estas limitaciones de edad no se aplicarán a los casos de adopciones entre parientes.
Tratándose de parejas, los límites de edad se aplicarán al cónyuge o conviviente más joven". -/
def diferenciaDeEdadValida (adoptante adoptado : Nat) (v : VinculoPrevio) : Bool :=
  v.parentesco.isSome ||
    (decide (adoptado + (if v.esHijoDeLaPareja then 10 else 14) ≤ adoptante) &&
      decide (adoptante ≤ adoptado + 45))

/-- Una solicitud de adopción. -/
structure SolicitudDeAdopcion where
  adoptantes : Adoptantes
  edadDelAdoptado : Nat
  vinculo : VinculoPrevio := {}
  deriving Repr

/-- Art. 159, numeral 4: "Ser mayores de veinticinco años", que se lee como veinticinco cumplidos
(I-1901). Numeral 6: la pareja "debe ser heterosexual y estar unida por más de tres años, en
matrimonio o unión de hecho que cumpla los requisitos legales". Art. 153, numeral 4: "La adopción
corresponderá únicamente a parejas legalmente constituidas por personas de distinto sexo. Tendrán la
misma oportunidad para adoptar tanto parejas de distinto sexo como personas sin pareja
heterosexuales". La Sentencia 109-21-IN/26 mantuvo la regla de las parejas; la condición que el
texto pone a quien adopta sin pareja se codifica tal como está escrita (I-1920). -/
def requisitosDeLosAdoptantes : Adoptantes → Bool
  | .unaPersona c heterosexual => decide (25 ≤ c.edad) && c.cumpleLoPersonal && heterosexual
  | .pareja a b distintoSexo meses dias =>
    decide (25 ≤ a.edad) && decide (25 ≤ b.edad) && a.cumpleLoPersonal && b.cumpleLoPersonal &&
      distintoSexo && masDeMeses 36 meses dias

/-- La solicitud cumple los Arts. 153, 157 y 159. -/
def adopcionProcede (s : SolicitudDeAdopcion) : Bool :=
  adoptablePorEdad s.edadDelAdoptado s.vinculo && requisitosDeLosAdoptantes s.adoptantes &&
    diferenciaDeEdadValida s.adoptantes.edadQueCuenta s.edadDelAdoptado s.vinculo

/-- Una niña de ocho años y una pareja de 40 y 30: cuenta la edad de quien tiene 30. -/
example : adopcionProcede ⟨.pareja { edad := 40 } { edad := 30 } true 48 0, 8, {}⟩ = true ∧
    adopcionProcede ⟨.pareja { edad := 60 } { edad := 24 } true 48 0, 8, {}⟩ = false ∧
    adopcionProcede ⟨.unaPersona { edad := 54 } true, 8, {}⟩ = false ∧
    adopcionProcede ⟨.unaPersona { edad := 53 } true, 8, {}⟩ = true := by decide

/-- La tía de 25 años puede adoptar a su sobrino de 17: entre parientes no hay diferencia mínima. -/
example : adopcionProcede ⟨.unaPersona { edad := 25 } true, 17,
    { parentesco := some CodigoCivil.tioYSobrino }⟩ = true := by decide

/-- Un delito con pena máxima de cinco años justos no impide adoptar; uno con pena máxima mayor, sí,
aunque la condena haya sido más corta. -/
example : ({ edad := 30, antecedentes := [.otro 60] } : Candidato).cumpleLoPersonal = true ∧
    ({ edad := 30, antecedentes := [.otro 61] } : Candidato).cumpleLoPersonal = false := by decide

/-! ## Comparación con `CivilFamilia` (I-1542) -/

/-- Lo que `CivilFamilia` recibe como un solo dato: los requisitos personales de cada adoptante y,
si es uno, la condición del Art. 153, numeral 4. -/
def demasRequisitos : Adoptantes → Bool
  | .unaPersona c heterosexual => c.cumpleLoPersonal && heterosexual
  | .pareja a b _ _ _ => a.cumpleLoPersonal && b.cumpleLoPersonal

/-- La misma solicitud con la forma que usa `CivilFamilia`. -/
def comoAdopcionAplicable (s : SolicitudDeAdopcion) : AdopcionAplicable where
  edadDelAdoptante := s.adoptantes.edadQueCuenta
  edadDelAdoptado := s.edadDelAdoptado
  excepcionDeAdulto := excepcionParaAdultos s.vinculo
  esHijoDeLaPareja := s.vinculo.esHijoDeLaPareja
  sonParientes := s.vinculo.parentesco.isSome
  mesesDeUnion := match s.adoptantes with
    | .unaPersona _ _ => none
    | .pareja _ _ _ m _ => some m
  parejaDeDistintoSexo := match s.adoptantes with
    | .unaPersona _ _ => true
    | .pareja _ _ d _ _ => d
  cumpleLosDemasRequisitos := demasRequisitos s.adoptantes

/-- La edad del adoptado (Art. 157) coincide siempre con `adoptableAplicable`. -/
theorem adoptable_coincide (s : SolicitudDeAdopcion) :
    adoptablePorEdad s.edadDelAdoptado s.vinculo =
      adoptableAplicable (comoAdopcionAplicable s) := rfl

/-- La diferencia de edad (Art. 159, numeral 5) coincide siempre con `diferenciaDeEdadAplicable`. -/
theorem diferencia_coincide (s : SolicitudDeAdopcion) :
    diferenciaDeEdadValida s.adoptantes.edadQueCuenta s.edadDelAdoptado s.vinculo =
      diferenciaDeEdadAplicable (comoAdopcionAplicable s) := rfl

/-- Días sueltos de unión, si es una pareja. -/
def Adoptantes.diasSueltos : Adoptantes → Nat
  | .unaPersona _ _ => 0
  | .pareja _ _ _ _ d => d

/-- Con la unión contada en meses completos, las dos versiones aceptan y rechazan lo mismo. -/
theorem requisitos_coinciden (s : SolicitudDeAdopcion) (h : s.adoptantes.diasSueltos = 0) :
    adopcionProcede s = requisitosAplicables (comoAdopcionAplicable s) := by
  obtain ⟨ad, e, v⟩ := s
  rw [Bool.eq_iff_iff]
  cases ad with
  | unaPersona c het =>
    simp only [adopcionProcede, requisitosAplicables, Bool.and_eq_true]
    simp only [requisitosDeLosAdoptantes, comoAdopcionAplicable, demasRequisitos,
      Adoptantes.edadQueCuenta, Bool.and_eq_true, decide_eq_true_eq, and_true]
    constructor
    · rintro ⟨⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨⟨h1, decide_eq_true h2⟩, h5⟩, h3, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h5⟩, h3, h4⟩
      exact ⟨⟨h1, ⟨of_decide_eq_true h2, h3⟩, h4⟩, h5⟩
  | pareja a b d m ds =>
    simp only [Adoptantes.diasSueltos] at h
    subst h
    have hu : masDeMeses 36 m 0 = true ↔ 36 < m := by simp [masDeMeses]
    simp only [adopcionProcede, requisitosAplicables, Bool.and_eq_true]
    simp only [requisitosDeLosAdoptantes, comoAdopcionAplicable, demasRequisitos,
      Adoptantes.edadQueCuenta, Bool.and_eq_true, decide_eq_true_eq, hu]
    constructor
    · rintro ⟨⟨h1, ⟨⟨⟨⟨h2, h2'⟩, h3⟩, h3'⟩, h4⟩, h6⟩, h5⟩
      exact ⟨⟨⟨⟨h1, decide_eq_true (by omega)⟩, h5⟩, h3, h3'⟩, h4, h6⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h5⟩, h3, h3'⟩, h4, h6⟩
      have h2 := of_decide_eq_true h2
      exact ⟨⟨h1, ⟨⟨⟨⟨by omega, by omega⟩, h3⟩, h3'⟩, h4⟩, h6⟩, h5⟩

/-- El borde donde no coinciden: una unión de tres años y un día ya es "más de tres años" y
`CivilFamilia`, que cuenta solo meses, la rechaza. -/
theorem tres_anios_y_un_dia :
    let s : SolicitudDeAdopcion := ⟨.pareja { edad := 40 } { edad := 38 } true 36 1, 8, {}⟩
    adopcionProcede s = true ∧ requisitosAplicables (comoAdopcionAplicable s) = false := by decide

/-! ## Arts. 152 y 161: efectos y consentimientos -/

/-- Art. 152: "La ley admite solamente la adopción plena", y "jurídicamente el hijo adoptivo se
asimila en todo al hijo consanguíneo." Con `hijos` biológicos y adoptivos, cada uno hereda una parte
igual. -/
def cuotaDelHijoAdoptivo (herencia biologicos adoptivos : Nat) : Nat := herencia / (biologicos + adoptivos)

/-- Si todos los hijos son adoptivos, la cuota es la que reparte `CivilFamilia`, y los padres de
sangre no reciben nada. -/
theorem cuota_como_civil_familia (herencia adoptivos : Nat) :
    repartoAplicable herencia adoptivos = (0, cuotaDelHijoAdoptivo herencia 0 adoptivos) := by
  simp [repartoAplicable, cuotaDelHijoAdoptivo]

/-- Quiénes consienten en una adopción (Art. 161). -/
structure Consentimientos where
  edadDelAdoptado : Nat
  adoptado : Bool
  /-- Un dato por cada progenitor que no fue privado de la patria potestad. -/
  progenitoresConPatriaPotestad : List Bool
  tutor : Option Bool := none
  /-- Cónyuge o conviviente de quien adopta. -/
  pareja : Option Bool := none
  /-- Un dato por cada progenitor de un padre o madre adolescente que consiente. -/
  progenitoresDelAdolescenteQueConsiente : List Bool := []
  deriving Repr

/-- Art. 161: consienten "Del adolescente que vaya a ser adoptado", "Del padre y la madre del niño,
niña o adolescente que se va a adoptar, que no hayan sido privados de la patria potestad", "Del
tutor del niño, niña o adolescente", "Del cónyuge o conviviente del adoptante, en los casos de
matrimonio o unión de hecho que reúna los requisitos legales" y "Los progenitores del padre o madre
adolescente que consienta para la adopción de su hijo." De los niños y niñas se considera la
opinión. -/
def consentimientosCompletos (c : Consentimientos) : Bool :=
  (c.adoptado || decide (c.edadDelAdoptado < 12)) &&
    c.progenitoresConPatriaPotestad.all id && c.tutor.getD true && c.pareja.getD true &&
    c.progenitoresDelAdolescenteQueConsiente.all id

/-- El consentimiento del adoptado hace falta desde los doce años, como en
`consienteElAdoptadoAplicable`. -/
theorem consentimiento_del_adoptado_coincide (c : Consentimientos) (h : c.adoptado = false)
    (hc : consentimientosCompletos c = true) :
    consienteElAdoptadoAplicable c.edadDelAdoptado = false := by
  simp only [consentimientosCompletos, h, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [consienteElAdoptadoAplicable, decide_eq_false_iff_not]
  omega

/-- Un progenitor privado de la patria potestad no aparece en la lista: su negativa no detiene la
adopción. -/
example : consentimientosCompletos ⟨13, true, [], some true, none, []⟩ = true ∧
    consentimientosCompletos ⟨13, true, [false], some true, none, []⟩ = false ∧
    consentimientosCompletos ⟨13, false, [true, true], none, none, []⟩ = false := by decide

/-- Art. 162: el consentimiento debe ser "libre, expreso, informado, personalísimo y no condicionado
por presión, amenaza, compensación económica, situación de pobreza o intervención indebida de
terceros." El informe del asesoramiento sale "en el plazo máximo de diez días contados a partir de
que concluyan dichas diligencias." -/
def consentimientoValido (libre expreso informado personal condicionado : Bool) : Bool :=
  libre && expreso && informado && personal && !condicionado

def informeDeAsesoramientoATiempo (diasDesdeLasDiligencias : Nat) : Bool :=
  decide (diasDesdeLasDiligencias ≤ 10)

/-! ## Arts. 156, 160 y 163: hermanos, tutor y adopciones prohibidas -/

/-- Art. 156: "Solamente en casos de excepción podrán separarse, por causa de adopción, niños, niñas
o adolescentes hermanos que mantengan relaciones familiares entre sí." La unidad se preserva "salvo
que existan razones técnicas debidamente motivadas", y el juez "no podrá disponer la adopción contra
la voluntad expresa del adolescente." -/
def puedenSepararseHermanos (relacionEntreSi razonesTecnicasMotivadas adolescenteSeOpone : Bool) : Bool :=
  !relacionEntreSi || (razonesTecnicasMotivadas && !adolescenteSeOpone)

/-- Art. 160: "El tutor puede adoptar al pupilo una vez que haya cesado legalmente de su cargo y se
hayan aprobado judicialmente las cuentas de su administración." -/
def tutorPuedeAdoptar (cesoEnElCargo cuentasAprobadasPorElJuez : Bool) : Bool :=
  cesoEnElCargo && cuentasAprobadasPorElJuez

/-- Art. 163: se prohíbe la adopción "De la criatura que está por nacer" y "Por parte de candidatos
predeterminados, salvo cuando el niño, niña o adolescente a adoptarse sea pariente dentro del cuarto
grado de consanguinidad del candidato a adoptante, o hijo del cónyuge o conviviente en los casos de
unión de hecho que reúna los requisitos legales." -/
def adopcionProhibida (porNacer candidatoPredeterminado : Bool) (v : VinculoPrevio) : Bool :=
  porNacer || (candidatoPredeterminado && !v.esHijoDeLaPareja &&
    match v.parentesco with
    | some c => decide (4 < c.grado)
    | none => true)

/-- Un pariente de quinto grado puede ser adoptado siendo adulto (Art. 157) pero no con el adoptante
escogido de antemano (Art. 163): los dos artículos usan grados distintos. -/
theorem quinto_grado_en_los_dos_articulos :
    let v : VinculoPrevio := { parentesco := some ⟨2, 3⟩ }
    adoptablePorEdad 19 v = true ∧ adopcionProhibida false true v = true := by decide

/-- Art. 154: la adopción "no puede ser sujeta a modalidades y, una vez perfeccionada, es
irrevocable." Una condición "se tendrá por no escrita, sin afectarse por ello la validez de la
adopción." -/
def valeLaAdopcionConCondicion (validaSinLaCondicion : Bool) (_condiciones : List String) : Bool :=
  validaSinLaCondicion

end LeyesEcuador.Ninez
