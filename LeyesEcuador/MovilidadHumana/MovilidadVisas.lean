import LeyesEcuador.MovilidadHumana.MovilidadResidencia
import LeyesEcuador.MovilidadHumana.MovilidadVisitantes

/-!
# Fin y cambio de la condición migratoria (Ley Orgánica de Movilidad Humana, Arts. 67 a 69)

Autor: Daniel Sánchez

Cómo termina una visa (terminación, cancelación o revocatoria), qué causas llevan a cada una y cuándo se
puede cambiar de categoría.

El Art. 65 y el Art. 68 tratan la misma ausencia larga con palabras distintas; la lectura elegida está en
I-3108.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que cambió los Arts. 68 y 69 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Arts. 67 y 68: tres formas de terminar -/

/-- Art. 67: "La condición migratoria cambia o se extingue por terminación, cancelación o revocatoria." -/
inductive FormaDeExtincion where
  | terminacion
  | cancelacion
  | revocatoria
  deriving DecidableEq, Repr

/-- Hechos sobre una visa y su titular. -/
structure EstadoDeLaVisa where
  tiempoCumplido : Bool := false
  pideCancelarla : Bool := false
  desaparecioElHechoGenerador : Bool := false
  obtuvoOtraCondicion : Bool := false
  /-- Reincidió en actos de naturaleza distinta a su categoría. -/
  reincideEnOtraActividad : Bool := false
  esResidente : Bool := true
  /-- Veces que la persona residente superó los plazos de ausencia autorizados. -/
  ausenciasExcedidas : Nat := 0
  esPermanente : Bool := false
  aniosCumplidos : Nat := 0
  diasContinuosFuera : Nat := 0
  condenaPrivativaDeLibertad : Bool := false
  fraudeComprobado : Bool := false
  victimaDeTrataOTrafico : Bool := false
  actosContraLaSeguridad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 68, numeral 5 de la cancelación: "La persona residente permanente que, transcurridos los dos primeros
años con su visa, se ha ausentado del país". El texto dice después "hasta por dos o" más "años continuos": leído
solo, alcanza a quien estuvo fuera dos años exactos. -/
def ausenciaDelArt68 (e : EstadoDeLaVisa) : Bool :=
  e.esPermanente && decide (2 ≤ e.aniosCumplidos) && decide (diasDeAnios 2 ≤ e.diasContinuosFuera)

/-- La misma ausencia según el Art. 65, que permite salir "hasta por dos años continuos" y quita la residencia
"pasado este tiempo". -/
def ausenciaDelArt65 (e : EstadoDeLaVisa) : Bool :=
  e.esPermanente && efectoDeAusencia e.aniosCumplidos 0 e.diasContinuosFuera == .pierdeLaResidencia

/-- Con dos años exactos fuera los dos artículos chocan: el Art. 65 todavía permite la ausencia y el Art. 68 ya
la cuenta como causal. -/
theorem choque_a_los_dos_anios :
    ausenciaDelArt65 { esPermanente := true, aniosCumplidos := 3, diasContinuosFuera := 730 } = false ∧
      ausenciaDelArt68 { esPermanente := true, aniosCumplidos := 3, diasContinuosFuera := 730 } = true := by
  decide

/-- Fuera de ese día los dos artículos dicen lo mismo. -/
theorem coinciden_en_lo_demas (e : EstadoDeLaVisa) (h : e.diasContinuosFuera ≠ 730) :
    ausenciaDelArt65 e = ausenciaDelArt68 e := by
  unfold ausenciaDelArt65 ausenciaDelArt68 efectoDeAusencia
  cases e.esPermanente
  · rfl
  · by_cases ha : e.aniosCumplidos < 2
    · have : ¬ 2 ≤ e.aniosCumplidos := by omega
      simp [ha, this]
    · have h2 : 2 ≤ e.aniosCumplidos := by omega
      by_cases hd : diasDeAnios 2 < e.diasContinuosFuera
      · have hd' : diasDeAnios 2 ≤ e.diasContinuosFuera := Nat.le_of_lt hd
        simp [ha, h2, hd, hd']
      · have hd' : ¬ diasDeAnios 2 ≤ e.diasContinuosFuera := by
          simp only [diasDeAnios] at *; omega
        simp [ha, h2, hd, hd']

/-- Art. 68: la autoridad cancela de oficio, entre otras causas, cuando "Han desaparecido los hechos que
justificaron la concesión de la condición migratoria", a "La persona que reincida en la práctica de actos de
naturaleza distinta a la categoría migratoria otorgada" y a "La persona residente que se ausente del país por
dos ocasiones superando los plazos autorizados por esta Ley". Para la ausencia de dos años se usa el límite del
Art. 65 (I-3108). -/
def cancelacionDeOficio (e : EstadoDeLaVisa) : Bool :=
  e.desaparecioElHechoGenerador || e.obtuvoOtraCondicion || e.reincideEnOtraActividad ||
    (e.esResidente && decide (2 ≤ e.ausenciasExcedidas)) || ausenciaDelArt65 e

/-- Art. 68: la revocatoria "es una sanción administrativa". Procede si "El titular ha obtenido sentencia
condenatoria ejecutoriada por delitos sancionados con pena privativa de libertad", si obtuvo la condición "de
manera fraudulenta, debidamente comprobada" y si cometió "actos que atenten contra la seguridad pública y
estructura del Estado". Del fraude "se excepcionan de esta sanción administrativa las víctimas de trata de
personas o tráfico ilícito de migrantes". -/
def revocatoria (e : EstadoDeLaVisa) : Bool :=
  e.condenaPrivativaDeLibertad || (e.fraudeComprobado && !e.victimaDeTrataOTrafico) || e.actosContraLaSeguridad

/-- Forma en que se extingue la condición. Si concurren varias, se toma la revocatoria, que además abre la
deportación por la causal 5 del Art. 143. Art. 68: "La terminación de la visa se produce cuando se ha cumplido
el tiempo para el cual fue autorizada la permanencia". Art. 68: la cancelación voluntaria se da "cuando la persona extranjera
ostenta una visa vigente" y se pide "previa su terminación": cumplido el tiempo, ya no cabe. -/
def formaDeExtincion (e : EstadoDeLaVisa) : Option FormaDeExtincion :=
  if revocatoria e then some .revocatoria
  else if (e.pideCancelarla && !e.tiempoCumplido) || cancelacionDeOficio e then some .cancelacion
  else if e.tiempoCumplido then some .terminacion
  else none

/-- Quien pide cancelar una visa ya vencida no la cancela: terminó. -/
example : formaDeExtincion { pideCancelarla := true } = some .cancelacion ∧
    formaDeExtincion { pideCancelarla := true, tiempoCumplido := true } = some .terminacion := by decide

/-- La excepción de las víctimas cubre solo el fraude: con una condena, la revocatoria procede igual. -/
theorem victima_exceptuada_solo_por_fraude (e : EstadoDeLaVisa) (hv : e.victimaDeTrataOTrafico = true) :
    revocatoria e = (e.condenaPrivativaDeLibertad || e.actosContraLaSeguridad) := by
  simp [revocatoria, hv]

/-- La primera ausencia de más de 180 días en un año no extingue la visa; la segunda la cancela. -/
theorem segunda_ausencia_cancela :
    efectoDeAusencia 0 200 200 = .superaElLimite ∧
      formaDeExtincion { esPermanente := true, aniosCumplidos := 1, ausenciasExcedidas := 1 } = none ∧
      formaDeExtincion { esPermanente := true, aniosCumplidos := 1, ausenciasExcedidas := 2 } =
        some .cancelacion := by decide

/-! ## Art. 69: cambio de condición o categoría -/

/-- Quién pide el cambio. `none` en `visitante` si es residente. -/
structure PedidoDeCambio where
  permanenciaVigente : Bool
  visitante : Option CategoriaVisitante := none
  vulnerabilidadMotivada : Bool := false
  deriving DecidableEq, Repr

/-- Art. 69: la persona extranjera "podrá cambiar su condición o categoría migratoria mientras tenga vigente su
permanencia autorizada en el país con excepción de las personas reconocidas como transeúntes". Pero "por razones
de vulnerabilidad debidamente motivadas", y según el reglamento, "podrán realizarse excepciones a esta
disposición". La excepción alcanza a las dos trabas, la de vigencia y la de transeúnte (I-3109). -/
def puedeCambiar (p : PedidoDeCambio) : Bool :=
  p.vulnerabilidadMotivada || (p.permanenciaVigente && p.visitante != some .transeunte)

/-- Una persona turista puede pasar a residente sin salir del país, si su permanencia está vigente. -/
example : puedeCambiar { permanenciaVigente := true, visitante := some .turista } = true ∧
    puedeCambiar { permanenciaVigente := false, visitante := some .turista } = false ∧
    puedeCambiar { permanenciaVigente := true, visitante := some .transeunte } = false := by decide

/-- Art. 69: "En ningún caso se mantendrá más de una condición o categoría migratoria." Por eso obtener otra
cancela la anterior (Art. 68, numeral 2 de la cancelación). -/
theorem nueva_condicion_cancela (e : EstadoDeLaVisa) (h : e.obtuvoOtraCondicion = true)
    (hr : revocatoria e = false) : formaDeExtincion e = some .cancelacion := by
  simp [formaDeExtincion, cancelacionDeOficio, h, hr]

end LeyesEcuador.MovilidadHumana
