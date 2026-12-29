/-!
# Transparencia activa: quién publica y qué falta (LOTAIP, Arts. 8 y 19)

Autor: Luis Reinoso

El Art. 8 enumera nueve clases de sujetos obligados. El Art. 19 obliga a seis de ellas a publicar
cada mes una información mínima de 24 numerales, en formato de datos abiertos. Aquí se calcula
quién tiene esa obligación, qué numerales le faltan en un mes y qué meses incumplió.

La ley no fija un día del mes para publicar, así que el modelo no califica una publicación de
tardía dentro del mes (I-3506). Las demás lecturas son I-3505 e I-3507, en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOTAIP

/-! ## Art. 8: sujetos obligados -/

/-- Art. 8: las clases de organismos y entidades obligadas. -/
inductive SujetoObligado where
  /-- Art. 8, literal a: "Los organismos y entidades que conforman el sector público, en los términos
  de los artículos 225 y 313 de la Constitución de la República del Ecuador, misma en la que se
  incluyen las empresas públicas". -/
  | sectorPublico
  /-- Art. 8, literal b: "Las personas jurídicas cuyas acciones o participaciones pertenezcan en todo
  o en parte al Estado, sobre el destino y manejo de los recursos públicos". -/
  | conParticipacionEstatal
  /-- Art. 8, literal c: "Las personas jurídicas que reciban, intermedien o manejen recursos
  públicos". -/
  | manejaRecursosPublicos
  /-- Art. 8, literal d: "Las personas naturales y jurídicas de derecho privado, delegatarias o
  concesionarias del Estado o que por cualquier forma contractual se encuentren prestando o
  administrando servicios públicos, en los términos manifestados en esta Ley". -/
  | delegatariaOConcesionaria
  /-- Art. 8, literal e: "Las corporaciones, fundaciones y organismos no gubernamentales (ONGs) aunque
  tengan el carácter de privadas y sean encargadas de la provisión o administración de bienes o
  servicios públicos, que mantengan convenios, contratos o cualquier forma contractual con
  instituciones públicas; y/u organismos internacionales, siempre y cuando la finalidad de su función
  sea pública, en lo que se refiera, únicamente, a la información producida total o parcialmente o
  relacionada con los fondos públicos recibidos". -/
  | ongUOrganismoInternacional
  /-- Art. 8, literal f: "Las entidades asociativas de los gobiernos autónomos descentralizados". -/
  | asociacionDeGobiernosLocales
  /-- Art. 8, literal g: "Las instituciones públicas que presten servicios de salud y educación". -/
  | saludOEducacionPublica
  /-- Art. 8, literal h: "Los partidos y movimientos políticos". -/
  | organizacionPolitica
  /-- Art. 8, literal i: "Las personas jurídicas de derecho privado que posean información pública en
  los términos manifestados en esta Ley". -/
  | privadaConInformacionPublica
  deriving Repr, DecidableEq

/-! ## Art. 19: quién publica cada mes -/

/-- Art. 19: "Los sujetos obligados establecidos en los literales a), b), d), f), g) y h) del artículo
8 de la presente Ley, difundirán a través de un portal informático web de información o a través de los
medios que dispongan, y que sean de fácil acceso y comprensión, la siguiente información mínima
actualizada mensualmente, que, para efectos de esta Ley, se la considera de naturaleza
obligatoria". Quedan fuera los literales c, e e i. -/
def literalDelArt19 : SujetoObligado → Bool
  | .manejaRecursosPublicos | .ongUOrganismoInternacional | .privadaConInformacionPublica => false
  | _ => true

/-- Una entidad puede estar en varios literales a la vez: publica si alguno está en el Art. 19
(I-3507). -/
def publicaCadaMes (clases : List SujetoObligado) : Bool := clases.any literalDelArt19

/-- Estar además en un literal excluido no quita la obligación. -/
theorem otro_literal_no_libera (c : SujetoObligado) (l : List SujetoObligado)
    (h : publicaCadaMes l = true) : publicaCadaMes (c :: l) = true := by
  simp_all [publicaCadaMes]

/-- Una fundación que recibe fondos públicos responde solicitudes, pero no publica los 24 numerales
por ese solo hecho. Un municipio sí los publica. -/
example : publicaCadaMes [.manejaRecursosPublicos, .ongUOrganismoInternacional] = false ∧
    publicaCadaMes [.sectorPublico, .manejaRecursosPublicos] = true := by decide

/-! ## Art. 19: qué numerales faltan -/

/-- Los numerales del Art. 19 que se pueden exigir: del 1 al 23. El 24 es "Otra información que la
entidad considere relevante para el ejercicio del derecho de acceso a la información pública, la
participación ciudadana y el control social": lo decide la propia entidad (I-3505). -/
def numeralesExigibles : List Nat := List.range' 1 23

/-- Los numerales que faltan en un mes. `noAplican` son los que no tienen contenido en esa entidad, por
ejemplo el 15 ("Texto íntegro de todos los contratos colectivos vigentes") si no hay ninguno; que sea
así entra como dato (I-3505). En el numeral 17, sobre audiencias y reuniones, "Se exceptúa lo
determinado como información confidencial o reservada". -/
def numeralesFaltantes (noAplican publicados : List Nat) : List Nat :=
  numeralesExigibles.filter fun n => !noAplican.contains n && !publicados.contains n

/-- Publicar más numerales nunca agrega faltantes. -/
theorem publicar_mas_no_agrega_faltantes (na p q : List Nat) (h : ∀ n ∈ p, n ∈ q) :
    ∀ n ∈ numeralesFaltantes na q, n ∈ numeralesFaltantes na p := by
  intro n hn
  simp only [numeralesFaltantes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at *
  exact ⟨hn.1, hn.2.1, fun hp => hn.2.2 (h n hp)⟩

/-- No publicar el numeral 24 no cuenta como falta. -/
theorem numeral_24_no_se_exige (na p : List Nat) : 24 ∉ numeralesFaltantes na p := by
  intro h
  have := (List.mem_filter.mp h).1
  revert this
  decide

example : numeralesFaltantes [15] ((List.range' 1 23).erase 15) = [] := by decide
example : numeralesFaltantes [15] [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22,
    23] = [8, 9] := by decide

/-- Si una entidad cumplió el Art. 19 en un mes. Los numerales se publican "en formato de datos
abiertos, promoviendo así su uso, difusión, redistribución y operabilidad". Quien no está en los
literales del Art. 19 no tiene que publicarlos; si los publica, el modelo no revisa el formato (I-3507).

Cumplir el Art. 19 no es cumplir toda la transparencia activa: los Arts. 20 a 30 piden más a ciertas
entidades, por ejemplo las actas de las sesiones de un municipio, y no están en este módulo. -/
def cumpleElArt19 (clases : List SujetoObligado) (noAplican publicados : List Nat)
    (enDatosAbiertos : Bool) : Bool :=
  !publicaCadaMes clases || ((numeralesFaltantes noAplican publicados).isEmpty && enDatosAbiertos)

/-- Un PDF escaneado con los 23 numerales no cumple. -/
example : cumpleElArt19 [.sectorPublico] [] (List.range' 1 23) false = false := by decide
example : cumpleElArt19 [.sectorPublico] [] (List.range' 1 23) true = true := by decide

/-- Los meses incumplidos entre `desde` y los `cuantos - 1` siguientes. Los meses se numeran seguidos y
cada uno se mira por separado: publicar en marzo no suple febrero (I-3506). El rango lo elige quien usa
la función: debe tener solo meses terminados y posteriores a los ciento ochenta días que la transitoria
segunda dio para adaptarse. -/
def mesesIncumplidos (cumple : Nat → Bool) (desde cuantos : Nat) : List Nat :=
  (List.range' desde cuantos).filter fun m => !cumple m

/-- No hay meses incumplidos si y solo si se cumplió en todos. -/
theorem sin_meses_incumplidos_iff (cumple : Nat → Bool) (d k : Nat) :
    mesesIncumplidos cumple d k = [] ↔ ∀ m, d ≤ m → m < d + k → cumple m = true := by
  simp [mesesIncumplidos, List.filter_eq_nil_iff, List.mem_range'_1]

end LeyesEcuador.LOTAIP
