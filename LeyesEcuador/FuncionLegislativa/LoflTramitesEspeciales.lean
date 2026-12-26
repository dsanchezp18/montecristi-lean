import LeyesEcuador.FuncionLegislativa.LoflUrgenciaYObjecion
import LeyesEcuador.Constitucion.Reformas
import LeyesEcuador.COOTAD.CreacionCircunscripciones

/-!
# Trámites especiales de ley y reforma constitucional (Ley Orgánica de la Función Legislativa, Arts. 66 a 73)

Autor: Daniel Sánchez

La iniciativa popular, la ley que crea una región, los impuestos, la ley
interpretativa y la enmienda o reforma parcial de la Constitución. Casi todas estas
reglas repiten la Constitución, y los teoremas lo comprueban. La ley agrega los
plazos de las comisiones.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 66: iniciativa popular -/

/-- Art. 66: la propuesta lleva "un número no inferior al cero punto veinte y cinco por ciento de
las personas inscritas en el registro electoral de la jurisdicción correspondiente", y la de reforma
constitucional "un número no inferior al uno por ciento". -/
def respaldoCiudadano (reformaConstitucional : Bool) (firmas registro : Nat) : Bool :=
  if reformaConstitucional then decide (registro ≤ firmas * 100) else decide (registro ≤ firmas * 400)

/-- Son los respaldos del Art. 103 de la Constitución. -/
theorem respaldo_como_art103 (f r : Nat) :
    respaldoCiudadano false f r = alcanza .iniciativaNormativa f r ∧
      respaldoCiudadano true f r = alcanza .reformaParcial f r := by
  simp only [respaldoCiudadano, alcanza, respaldoMinimo, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

/-- Art. 66: el órgano "tendrá un plazo de ciento ochenta días para tratar la propuesta; si no lo
hace, la propuesta entrará en vigencia". -/
def propuestaVigentePorSilencio (dias : Nat) (laTrato : Bool) : Bool := !laTrato && decide (180 < dias)

/-- Los plazos máximos del trámite ordinario no sirven para una propuesta popular: suman 543 días y
a los 181 la propuesta ya rige. -/
theorem tramite_ordinario_no_cabe_en_180 :
    propuestaVigentePorSilencio plazosDelTramiteOrdinario.sum false = true := by decide

/-- Lo que la Presidencia puede hacer con una ley aprobada. -/
inductive ObjecionPresidencial where
  | ninguna
  | parcial
  | total
  deriving Repr, DecidableEq

/-- Art. 66: "Cuando se trate de un proyecto de ley, la Presidenta o Presidente de la República
podrá enmendar el proyecto pero no vetarlo totalmente." -/
def objecionPermitida (deIniciativaPopular : Bool) (o : ObjecionPresidencial) : Bool :=
  !(deIniciativaPopular && o == .total)

/-- El veto total solo cae sobre los demás proyectos. -/
theorem sin_veto_total_a_la_ciudadania (o : ObjecionPresidencial) :
    objecionPermitida true o = true ↔ o ≠ .total := by
  cases o <;> decide

/-- Art. 66: si la Función Legislativa no trata una reforma constitucional ciudadana "en el plazo de
un año", se puede pedir consulta popular "sin necesidad de presentar el ocho por ciento de
respaldo". Respaldo que hace falta para pedirla, en diezmilésimas del registro. -/
def respaldoParaConsulta (diasSinTratarla : Nat) : Nat :=
  if 365 < diasSinTratarla then respaldoMinimo .reformaParcial else respaldoMinimo .enmiendaReferendum

/-- Tras un año de silencio, el uno por ciento que ya se reunió hace el trabajo del ocho. -/
example : respaldoParaConsulta 365 = 800 ∧ respaldoParaConsulta 366 = 100 := by decide

/-- Art. 66: "Mientras se tramite una propuesta ciudadana de reforma constitucional no podrá
presentarse otra." -/
def puedePresentarReformaCiudadana (otraEnTramite : Bool) (firmas registro : Nat) : Bool :=
  !otraEnTramite && respaldoCiudadano true firmas registro

/-! ## Art. 67: región autónoma -/

/-- Lo que pasa con una propuesta de región. `negacion` es la votación de la Asamblea para negar, si la
hubo: el día y los votos. `diaDeLaCorte` es el día del dictamen, si lo hubo, o el día en que se
pregunta. -/
structure PropuestaDeRegion where
  dia : Nat
  aprobadaPorLaAsamblea : Bool
  negacion : Option (Nat × Nat)
  miembros : Nat
  diaDeLaCorte : Nat
  dictamen : Option Bool
  provincias : List (Nat × Nat)
  deriving Repr

/-- Art. 67: "La Asamblea Nacional aprobará en un plazo máximo de ciento veinte días el proyecto de
ley, y en caso de no pronunciarse dentro de este plazo se considerará aprobado. Para negar o
archivar el proyecto de ley, la Asamblea Nacional requerirá el voto favorable de la mayoría
calificada." La negativa cuenta solo si se vota dentro de los 120 días: después el proyecto ya está
aprobado. -/
def leyDeRegionAprobada (p : PropuestaDeRegion) : Bool :=
  p.aprobadaPorLaAsamblea ||
    aprobadoPorSilencio p.dia
      (p.negacion.any (fun (d, v) => decide (d ≤ 120) && puedeNegarProyectoRegion v p.miembros))

/-- Una votación para negar que se queda en 100 votos de 151 no niega: pasado el día 120, el
proyecto queda aprobado. -/
theorem negar_a_medias_aprueba :
    leyDeRegionAprobada ⟨121, false, some (120, 100), 151, 0, none, []⟩ = true ∧
      leyDeRegionAprobada ⟨121, false, some (120, 101), 151, 0, none, []⟩ = false ∧
      leyDeRegionAprobada ⟨120, false, some (120, 100), 151, 0, none, []⟩ = false := by decide

/-- Los mismos 101 votos, reunidos el día 121, llegan tarde. -/
example : leyDeRegionAprobada ⟨200, false, some (121, 101), 151, 0, none, []⟩ = true := by decide

/-- Art. 67: el dictamen de la Corte "se emitirá en un plazo máximo de cuarenta y cinco días, y en
caso de no emitirse dentro de éste se entenderá que el dictamen es favorable". Un dictamen contrario
que llega tarde no quita el favorable que ya dio el silencio. -/
def dictamenDeRegionFavorable (p : PropuestaDeRegion) : Bool :=
  match p.dictamen with
  | some d => d || decide (45 < p.diaDeLaCorte)
  | none => decide (45 < p.diaDeLaCorte)

/-- El dictamen contrario vale el día 45 y no el día 90. -/
example : dictamenDeRegionFavorable ⟨121, false, none, 151, 45, some false, []⟩ = false ∧
    dictamenDeRegionFavorable ⟨121, false, none, 151, 90, some false, []⟩ = true := by decide

/-- Es la regla de la primera revisión del Art. 16 del COOTAD, que además fija diez días para
revisar un estatuto corregido. -/
theorem dictamen_como_cootad (p : PropuestaDeRegion) (h : p.dictamen = none) :
    dictamenDeRegionFavorable p = COOTAD.dictamenFavorablePorSilencio p.diaDeLaCorte false false := by
  simp [dictamenDeRegionFavorable, h, COOTAD.dictamenFavorablePorSilencio, COOTAD.plazoDeLaCorte]

/-- Art. 67: la ley y el estatuto rigen si la consulta se aprueba "por la mayoría absoluta de los
votos válidamente emitidos en cada provincia". -/
def regionConstituida (p : PropuestaDeRegion) : Bool :=
  leyDeRegionAprobada p && dictamenDeRegionFavorable p && COOTAD.consultaDeRegionAprobada p.provincias

/-- La Asamblea y la Corte pueden callar y la región nace igual, si cada provincia vota a favor.
Basta que una vote en contra para que no nazca. -/
theorem region_con_dos_silencios :
    regionConstituida ⟨121, false, none, 151, 46, none, [(60, 100), (51, 100)]⟩ = true ∧
      regionConstituida ⟨121, false, none, 151, 46, none, [(90, 100), (50, 100)]⟩ = false := by decide

/-! ## Art. 68: impuestos -/

/-- Art. 68: "Sólo por iniciativa de la Función Ejecutiva y mediante el trámite ordinario previsto
en esta Ley, la Asamblea Nacional podrá establecer, modificar, exonerar o extinguir impuestos." -/
def tramiteDeImpuestosValido (iniciativaDelEjecutivo tramiteOrdinario : Bool) : Bool :=
  iniciativaDelEjecutivo && tramiteOrdinario

/-- El Art. 140 de la Constitución deja enviar proyectos urgentes en materia económica sin apartar
los de impuestos. Si el trámite urgente no se cuenta como "ordinario", este artículo no los admite
(I-2623). -/
theorem impuestos_por_urgente :
    puedeEnviarUrgente false false = true ∧ tramiteDeImpuestosValido true false = false := by decide

/-! ## Arts. 70 a 72: ley interpretativa -/

/-- Art. 70: tienen iniciativa "todos aquellos enumerados en el artículo 134 de la Constitución de
la República". Son los del Art. 54 (`puedeProponer`): una ley interpretativa no pide un respaldo
distinto. -/
def puedeProponerInterpretativa (p : Proponente) : Bool := puedeProponer p

example : puedeProponerInterpretativa (.asambleistas false 8 151) = true ∧
    puedeProponerInterpretativa (.asambleistas false 7 151) = false := by decide

/-- Art. 71: el informe para primer debate se remite "en el plazo máximo de treinta días desde la
recepción del proyecto de ley". En lo demás rigen "las mismas condiciones detalladas en esta ley,
para el trámite de las leyes": el mínimo de veinte días del Art. 58 sigue. -/
def informeInterpretativoATiempo (dias : Nat) : Bool := decide (20 ≤ dias) && decide (dias ≤ 30)

/-- Art. 71: "La comisión tendrá el mismo plazo" para el informe de segundo debate, "una vez agotado el
primer debate". El mínimo de veinte días es del informe para primer debate; el Art. 61 no fija uno para
el segundo. -/
def informeInterpretativoSegundoDebateATiempo (dias : Nat) : Bool := decide (dias ≤ 30)

/-- El día 10 es pronto para el primer informe y no para el segundo. -/
example : informeInterpretativoATiempo 10 = false ∧
    informeInterpretativoSegundoDebateATiempo 10 = true ∧
    informeInterpretativoSegundoDebateATiempo 31 = false := by decide

/-- Todo informe interpretativo para primer debate a tiempo lo estaría también en el trámite ordinario. -/
theorem interpretativo_dentro_del_ordinario (d : Nat) (h : informeInterpretativoATiempo d = true) :
    informePrimerDebateATiempo d none false = true := by
  simp only [informeInterpretativoATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [informePrimerDebateATiempo, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Arts. 71 y 72: la ley interpretativa se aprueba "con la mayoría absoluta de sus miembros" y
después "deberá ser tramitado conforme lo prescrito en los Art. 63 al 65 de esta Ley". Desde la
sentencia 009-13-SIN-CC pasa por la sanción de la Presidencia de la República como cualquier otra.
Aquí, la que se promulga porque la Presidencia calló. -/
def leyInterpretativaPorSilencio (votos miembros diasDesdeElEnvio : Nat) (objetada : Bool) : Bool :=
  apruebaLey .otra votos miembros && sancionadaPorSilencio diasDesdeElEnvio objetada

example : leyInterpretativaPorSilencio 77 151 31 false = true ∧
    leyInterpretativaPorSilencio 77 151 31 true = false ∧
    leyInterpretativaPorSilencio 76 151 31 false = false := by decide

/-! ## Art. 73: enmienda y reforma parcial -/

/-- Art. 73: la comisión ocasional informa "dentro del plazo máximo de sesenta días" y no "en un
plazo menor a los treinta días". -/
def informeConstitucionalATiempo (dias : Nat) : Bool := decide (30 ≤ dias) && decide (dias ≤ 60)

/-- Art. 73: la enmienda la propone "un número no inferior a la tercera parte", tiene "dos debates",
"el segundo debate se realizará de modo impostergable en los treinta días siguientes al año de
realizado el primero", y se aprueba con "la mayoría calificada de sus integrantes". -/
def apruebaEnmiendaLofl (firmantes debates diasEntreDebates votos miembros : Nat) : Bool :=
  alMenos 1 3 firmantes miembros && debates == 2 && segundoDebateEnmiendaValido diasEntreDebates
    && calificada votos miembros

/-- Art. 73: la reforma parcial empieza con una "resolución tomada por la mayoría absoluta", tiene
"al menos dos debates", el segundo "al menos noventa días después del primero", y se aprueba con "la
mayoría absoluta de sus integrantes". Va a referéndum "dentro de los cuarenta y cinco días
siguientes". -/
def apruebaReformaParcialLofl (votosIniciativa debates diasEntreDebates votos miembros : Nat) : Bool :=
  absolutaLofl votosIniciativa miembros && decide (2 ≤ debates)
    && segundoDebateReformaValido diasEntreDebates && absolutaLofl votos miembros

/-- La enmienda de esta ley cumple los votos y las firmas del Art. 441 de la Constitución. -/
theorem enmienda_como_art441 (f d k v n : Nat) (h : apruebaEnmiendaLofl f d k v n = true) :
    iniciaEnmienda f n = true ∧ segundoDebateEnmiendaValido k = true ∧ apruebaEnmienda v n = true := by
  simp only [apruebaEnmiendaLofl, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.2, h.2⟩

/-- La reforma parcial de esta ley cumple el Art. 442 de la Constitución, que no dice con cuántos
votos se aprueba en el segundo debate; la mayoría absoluta la pone la ley. -/
theorem reforma_como_art442 (i d k v n : Nat) (h : apruebaReformaParcialLofl i d k v n = true) :
    iniciaReformaParcial i n = true ∧ segundoDebateReformaValido k = true := by
  simp only [apruebaReformaParcialLofl, Bool.and_eq_true] at h
  exact ⟨(absolutaLofl_es_la_de_la_constitucion i n).symm.trans h.1.1.1, h.1.2⟩

/-- La reforma, que cambia más, pide menos votos en la Asamblea que la enmienda: 77 contra 101. Lo
que falta lo pone el referéndum. -/
theorem reforma_pide_menos_votos :
    apruebaReformaParcialLofl 77 2 90 77 151 = true ∧ apruebaEnmiendaLofl 51 2 366 100 151 = false ∧
      apruebaEnmiendaLofl 51 2 366 101 151 = true := by decide

/-- Art. 73: "la votación se realizará respecto de cada uno de los artículos propuestos, quedando
prohibida la votación del texto por secciones o bloques". Vale una votación por artículo. -/
def votacionPorArticulos (articulos votaciones : Nat) : Bool := articulos == votaciones

example : votacionPorArticulos 15 15 = true ∧ votacionPorArticulos 15 1 = false := by decide

end LeyesEcuador.FuncionLegislativa
