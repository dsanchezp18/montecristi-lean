import LeyesEcuador.CodigoDemocracia.ConsultasYRevocatoria
import LeyesEcuador.Constitucion.Reformas
import LeyesEcuador.Constitucion.Ambiente
import LeyesEcuador.ParticipacionCiudadana.LopcRevocatoria

/-!
# Reforma constitucional por iniciativa popular y consulta popular (Ley Orgánica de Participación Ciudadana, Arts. 13 a 15, 17, 18 y 20 a 24)

Autor: Daniel Sánchez

Cuántas firmas y qué mayorías pide la ley para enmendar o reformar la Constitución y para pedir una
consulta. Casi todo repite la Constitución (Arts. 103, 104, 441, 442 y 444) y el Código de la
Democracia (Arts. 187 a 197), y se prueba igual. Difieren tres cosas: la ley excluye de la consulta
el gasto público, nombra otro porcentaje al eximir de firmas cuando la Asamblea no trata la
reforma, y permite revocar a asambleístas sin firmas en caso de desacato.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Arts. 13 a 15: enmienda y reforma parcial -/

/-- Art. 13: "el respaldo de al menos el ocho por ciento (8%) de las personas inscritas en el
registro electoral nacional". Art. 14: "deberá contar con el respaldo de, al menos, el uno por
ciento (1%) de las ciudadanas y los ciudadanos inscritos en el registro electoral nacional". -/
def respaldoReformaLopc (enmienda : Bool) : Nat := if enmienda then 800 else 100

/-- Son los porcentajes de la Constitución y del Código de la Democracia. -/
theorem respaldo_reforma_tres_normas :
    respaldoReformaLopc true = respaldoMinimo .enmiendaReferendum ∧
      respaldoReformaLopc true = CodigoDemocracia.respaldoEnmiendaArt187 ∧
      respaldoReformaLopc false = respaldoMinimo .reformaParcial ∧
      respaldoReformaLopc false = CodigoDemocracia.respaldoReformaArt188 := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 13: la enmienda procede "siempre que no altere su estructura fundamental, o el carácter y
elementos constitutivos del Estado, que no establezca restricciones a los derechos y garantías, o
que no modifique el procedimiento de reforma de la Constitución". Las condiciones se exigen juntas,
como en I-61. Art. 14: la reforma parcial cubre propuestas "que no supongan una restricción a los
derechos y garantías constitucionales, ni modifiquen el procedimiento de reforma de la propia
Constitución". -/
def viaCiudadanaAdmite (enmienda : Bool) (c : CambioConstitucional) : Bool :=
  !c.restringeDerechos && !c.cambiaProcedimiento && (!enmienda || !c.alteraEstructura)

/-- Los límites son los de los Arts. 441 y 442 de la Constitución. -/
theorem limites_de_la_constitucion (c : CambioConstitucional) :
    viaCiudadanaAdmite true c = admite .enmiendaReferendum c ∧
      viaCiudadanaAdmite false c = admite .reformaParcial c := by
  cases c with
  | mk a r p => cases a <;> cases r <;> cases p <;> decide

/-- Art. 15: los proyectos, "previa la recolección de firmas, deben ser enviados a la Corte
Constitucional para que se indique cuál de los procedimientos previstos en la Constitución
corresponde". Sin ese dictamen no se empieza a firmar. -/
def puedeRecolectarFirmas (enviadoALaCorte corteIndicoElProcedimiento : Bool) : Bool :=
  enviadoALaCorte && corteIndicoElProcedimiento

/-! ## Art. 17: si la Asamblea no trata la reforma -/

/-- Art. 17: "La Asamblea Nacional deberá tratar la propuesta popular de reforma constitucional en
el plazo máximo de un año contado desde la fecha en que fuera notificada por el Consejo Nacional
Electoral." Un año son 365 días (I-02). Art. 17: si no se tramita, los proponentes piden la
consulta "sin necesidad de volver a presentar el respaldo del uno por ciento (1%) de las personas
inscritas en el registro electoral nacional". `tramitada` es el día en que la Asamblea la tramitó, si
lo hizo; los días se cuentan desde la notificación. Tramitarla después del año no quita el derecho a la
consulta. Las firmas nuevas que se piden, en centésimas de punto; `none` si no se puede pedir la
consulta. -/
def respaldoNuevoParaConsulta (tramitada : Option Nat) (hoy : Nat) : Option Nat :=
  if !tramitada.any (fun d => decide (d ≤ 365)) && decide (365 < hoy) then some 0 else none

/-- La Constitución (Art. 103) y el Código de la Democracia (Art. 192) eximen del 8 %; la ley, del
1 % ya presentado. El resultado es el mismo: cero firmas nuevas (I-2709). -/
theorem exencion_distinta_mismo_efecto (d : Nat) (h : 365 < d) :
    respaldoNuevoParaConsulta none d
      = some (CodigoDemocracia.respaldoConsultaPorOmision false) := by
  simp [respaldoNuevoParaConsulta, CodigoDemocracia.respaldoConsultaPorOmision, h]

/-- Los porcentajes que nombran las normas sí son distintos: el de la ley es la octava parte. -/
theorem porcentaje_eximido_distinto :
    respaldoReformaLopc false * 8 = Constitucion.omitidoArt103 := rfl

example : respaldoNuevoParaConsulta none 365 = none := by decide
example : respaldoNuevoParaConsulta none 366 = some 0 := by decide

/-- Tramitada el día 365, no hay consulta; el día 380 ya es tarde. -/
example : respaldoNuevoParaConsulta (some 365) 400 = none ∧
    respaldoNuevoParaConsulta (some 380) 400 = some 0 := by decide

/-- Art. 17: "El Consejo Nacional Electoral convocará a consulta popular en el plazo de siete días y
la consulta se realizará máximo en los sesenta días posteriores." -/
def consultaPorOmisionLopc (diasConvocatoria diasVotacion : Nat) : Bool :=
  diasConvocatoria ≤ 7 && diasVotacion ≤ 60

theorem consulta_por_omision_como_art192 (c v : Nat) :
    consultaPorOmisionLopc c v = CodigoDemocracia.consultaPorOmisionATiempo c v := rfl

/-- Art. 17: "Mientras se tramite una propuesta ciudadana de reforma constitucional, no podrá
presentarse otra." -/
def otraReformaPresentable (hayUnaEnTramite : Bool) : Bool := !hayUnaEnTramite

theorem otra_reforma_como_art192 (h : Bool) :
    otraReformaPresentable h = CodigoDemocracia.puedePresentarReforma h := rfl

/-! ## Art. 18: desacato de lo aprobado -/

/-- Contra quién se dirige el reclamo por desacato. -/
inductive ResponsableDelDesacato where
  | asambleista
  | otraAutoridad
  deriving Repr, DecidableEq

/-- Art. 18: "En caso de desacato de lo aprobado, la ciudadanía podrá demandar la revocatoria del
mandato de las integrantes y los integrantes de la Asamblea Nacional o la destitución de la
autoridad pública responsable." Art. 18: "En el primer caso, no se requerirá cumplir el requisito
de recolección de firmas." Las firmas para revocar a asambleístas según la letra de esta ley, en
centésimas de punto: sin desacato, las de la escala del Art. 26, según los electores de la
circunscripción. `none` cuando la vía no es la revocatoria, sino la destitución. -/
def respaldoPorDesacatoSegunLaLey (hayDesacato : Bool) (electores : Nat) :
    ResponsableDelDesacato → Option Nat
  | .asambleista => some (if hayDesacato then 0 else escalaRevocatoria electores)
  | .otraAutoridad => none

/-- El choque: el Art. 105 de la Constitución pide al menos el 10 % para toda autoridad que no sea
la Presidencia y no exceptúa el desacato; la ley lo deja en cero. -/
theorem desacato_por_debajo_del_piso (e : Nat) :
    respaldoPorDesacatoSegunLaLey true e .asambleista = some 0 ∧
      0 < Constitucion.respaldoRevocatoria false := ⟨rfl, by decide⟩

/-- Las firmas que se exigen: las de la ley, y nunca menos que el piso del Art. 105 de la
Constitución, que prevalece (I-2710). -/
def respaldoPorDesacato (hayDesacato : Bool) (electores : Nat) (r : ResponsableDelDesacato) :
    Option Nat :=
  (respaldoPorDesacatoSegunLaLey hayDesacato electores r).map
    (max (Constitucion.respaldoRevocatoria false))

/-- Con desacato, revocar a un asambleísta pide el 10 %, sea cual sea su circunscripción. -/
theorem con_desacato_el_piso (e : Nat) :
    respaldoPorDesacato true e .asambleista = some (Constitucion.respaldoRevocatoria false) := rfl

/-- Sin desacato, pide la escala del Art. 26, que nunca baja del piso. -/
theorem sin_desacato_la_escala (e : Nat) :
    respaldoPorDesacato false e .asambleista = some (escalaRevocatoria e) := by
  show some (max (Constitucion.respaldoRevocatoria false) (escalaRevocatoria e)) = _
  rw [Nat.max_eq_right (escala_respeta_el_piso e)]

/-- El desacato rebaja las firmas hasta el piso, salvo en las circunscripciones de más de 300.000
electores, que ya están en él. -/
theorem desacato_no_rebaja_solo_en_las_grandes (e : Nat) :
    respaldoPorDesacato true e .asambleista = respaldoPorDesacato false e .asambleista ↔
      300000 < e := by
  rw [con_desacato_el_piso, sin_desacato_la_escala, Option.some.injEq, eq_comm]
  exact minimo_constitucional_solo_en_las_grandes e

/-- En una provincia de 90.000 electores se pide el 15 %, y el 10 % si hay desacato. -/
example : respaldoPorDesacato false 90000 .asambleista = some 1500 ∧
    respaldoPorDesacato true 90000 .asambleista = some 1000 := by decide

/-! ## Arts. 20 y 21: consulta de los gobiernos autónomos y de la ciudadanía -/

/-- Art. 20: los gobiernos autónomos piden la consulta "con la decisión debidamente certificada de
las tres cuartas partes de sus integrantes". Art. 20: "Se requerirá dictamen previo de la Corte
Constitucional sobre la constitucionalidad de las preguntas propuestas." -/
def gadPideConsultaLopc (votos integrantes : Nat) (certificada dictamenFavorable : Bool) : Bool :=
  gadPuedePedirConsulta votos integrantes && certificada && dictamenFavorable

/-- Con decisión certificada y dictamen, la mayoría es la del Art. 104 de la Constitución y la del
Art. 195 del Código de la Democracia. -/
theorem mayoria_gad_tres_normas (v i : Nat) :
    gadPideConsultaLopc v i true true = gadPuedePedirConsulta v i ∧
      gadPideConsultaLopc v i true true = CodigoDemocracia.gadPideConsultaArt195 v i := by
  simp [gadPideConsultaLopc, CodigoDemocracia.art195_es_art104_gad]

/-- Un concejo de 11 necesita 9 votos: 8 no llegan a tres cuartos. -/
example : gadPideConsultaLopc 9 11 true true = true ∧
    gadPideConsultaLopc 8 11 true true = false := by decide

/-- Quién pide la consulta. -/
inductive SolicitanteConsulta where
  | presidencia
  | gobiernoAutonomo
  | ciudadania
  deriving Repr, DecidableEq

/-- De qué trata la pregunta. -/
inductive TemaDeConsulta where
  | tributos
  | gastoDelGobiernoCentral
  | otroGastoPublico
  | organizacionDelPais
  | otro
  deriving Repr, DecidableEq

/-- Art. 20: las consultas de los gobiernos autónomos "no podrán referirse a asuntos relativos a
tributos, a gasto público del gobierno central o a la organización político administrativa del
país". -/
def temaVedadoArt20 : TemaDeConsulta → Bool
  | .tributos | .gastoDelGobiernoCentral | .organizacionDelPais => true
  | .otroGastoPublico | .otro => false

/-- Art. 21: "Las consultas populares solicitadas por los gobiernos autónomos descentralizados o la
ciudadanía no podrán referirse a asuntos relativos a tributos, a gasto público o a la organización
político administrativa del país, salvo lo dispuesto en la Constitución." -/
def temaVedadoArt21 : TemaDeConsulta → Bool
  | .otro => false
  | _ => true

/-- El tema que puede consultar cada solicitante. A los gobiernos autónomos se les aplican los dos
artículos (I-2711); a la Presidencia, ninguno: el Art. 19 le deja los asuntos que estime
convenientes. `salvedad` es el caso que la propia Constitución permite. -/
def temaConsultable (s : SolicitanteConsulta) (t : TemaDeConsulta) (salvedad : Bool) : Bool :=
  match s with
  | .presidencia => true
  | .gobiernoAutonomo => !temaVedadoArt20 t && (!temaVedadoArt21 t || salvedad)
  | .ciudadania => !temaVedadoArt21 t || salvedad

/-- El Art. 21 absorbe al 20: lo que el 20 prohíbe a un gobierno autónomo, el 21 también lo
prohíbe. -/
theorem art21_absorbe_art20 (t : TemaDeConsulta) (h : temaVedadoArt20 t = true) :
    temaVedadoArt21 t = true := by
  cases t <;> simp_all [temaVedadoArt20, temaVedadoArt21]

/-- La ley es más estricta que el Código de la Democracia (Art. 195), que solo excluye tributos y
organización político administrativa: una consulta ciudadana sobre gasto público pasa allá y no
aquí. -/
theorem gasto_publico_solo_lo_excluye_la_lopc :
    CodigoDemocracia.temaPermitidoArt195 true false = true ∧
      temaConsultable .ciudadania .otroGastoPublico false = false := ⟨rfl, rfl⟩

/-- Art. 21: "Cuando la consulta sea de carácter nacional, el petitorio contará con el respaldo de
un número no inferior al cinco por ciento (5%) de las personas inscritas en el registro electoral;
cuando sea de carácter local, el respaldo será de un número no inferior al diez por ciento (10%)
del correspondiente registro electoral." Art. 21: la del exterior "requerirá el respaldo de un
número no inferior al cinco por ciento (5%) de las personas inscritas en el registro electoral de
la circunscripción especial". -/
def respaldoConsultaLopc : PedidoCiudadano → Option Nat
  | .consultaNacional => some 500
  | .consultaLocal => some 1000
  | .consultaExterior => some 500
  | _ => none

/-- Son los porcentajes del Art. 104 de la Constitución y del Art. 195 del Código de la
Democracia. -/
theorem respaldo_consulta_tres_normas (p : PedidoCiudadano) (n : Nat)
    (h : respaldoConsultaLopc p = some n) :
    n = respaldoMinimo p ∧ n = CodigoDemocracia.respaldoConsultaArt195 p := by
  cases p <;> simp_all [respaldoConsultaLopc, respaldoMinimo,
    CodigoDemocracia.respaldoConsultaArt195]

/-- Art. 21: "En todos los casos, se requerirá dictamen previo de la Corte Constitucional sobre la
constitucionalidad de las preguntas propuestas." La ciudadanía necesita las firmas, un tema
permitido y el dictamen. -/
def ciudadaniaPideConsulta (p : PedidoCiudadano) (firmas registro : Nat) (tema : TemaDeConsulta)
    (salvedad dictamenFavorable : Bool) : Bool :=
  match respaldoConsultaLopc p with
  | none => false
  | some r => registro * r ≤ firmas * 10000 && temaConsultable .ciudadania tema salvedad
      && dictamenFavorable

/-- En un cantón de 40.000 electores hacen falta 4.000 firmas, y con ellas la pregunta sobre
tributos tampoco pasa. -/
example : ciudadaniaPideConsulta .consultaLocal 4000 40000 .otro false true = true ∧
    ciudadaniaPideConsulta .consultaLocal 3999 40000 .otro false true = false ∧
    ciudadaniaPideConsulta .consultaLocal 4000 40000 .tributos false true = false := by decide

/-! ## Arts. 22 y 23: recursos no renovables y nuevas regiones -/

/-- Art. 22: "El pleno de la Asamblea Nacional, en dos debates y por mayoría absoluta de sus
integrantes, podrá declarar de interés nacional la petición de la Presidenta o Presidente de la
República en relación con la explotación de recursos no renovables en áreas protegidas y en zonas
declaradas como intangibles, incluida la explotación forestal." -/
def declaraInteresNacional (peticionPresidencial : Bool) (debates votos miembros : Nat) : Bool :=
  peticionPresidencial && 2 ≤ debates && mayoriaDeLaAsamblea votos miembros

/-- La declaratoria completa la excepción del Art. 407 de la Constitución: ese artículo no dice con
qué votos ni en cuántos debates; esta ley sí. -/
theorem declaratoria_abre_la_excepcion (p : Bool) (d v m : Nat)
    (h : declaraInteresNacional p d v m = true) :
    extraccionPermitida .areaProtegida p (declaraInteresNacional p d v m) = true := by
  have hp : p = true := by
    simp only [declaraInteresNacional, Bool.and_eq_true] at h
    exact h.1.1
  subst hp
  simpa [extraccionPermitida] using h

example : declaraInteresNacional true 2 77 151 = true ∧ declaraInteresNacional true 2 76 151 = false := by
  decide
example : declaraInteresNacional true 1 151 151 = false := by decide

/-- Art. 23: la ley y el estatuto se promulgan si la consulta es "aprobada por la mayoría absoluta
de los votos válidos emitidos en cada provincia o cantón". Cada par es (votos por el sí, votos
válidos). -/
def seConformaLaRegion (dictamenFavorable leyAprobada : Bool) (escrutinios : List (Nat × Nat)) :
    Bool :=
  dictamenFavorable && leyAprobada && escrutinios.all (fun e => mayoriaAbsoluta e.1 e.2)

theorem region_como_art196 (l : List (Nat × Nat)) :
    seConformaLaRegion true true l = CodigoDemocracia.apruebaEstatutoRegional l := by
  simp [seConformaLaRegion, CodigoDemocracia.apruebaEstatutoRegional]

/-! ## Art. 24: asamblea constituyente -/

/-- Quién pide la consulta para una asamblea constituyente. -/
inductive PideConstituyente where
  | presidencia
  | asamblea (votos miembros : Nat)
  | ciudadania (firmas registroNacional registroExterior : Nat)
  deriving Repr

/-- Art. 24: la consulta la piden la Presidencia, "las dos terceras partes de la Asamblea Nacional o
por el doce por ciento (12%) de las personas inscritas en el registro electoral nacional y del
exterior". El registro es la suma de los dos (I-2712). -/
def puedePedirConstituyente : PideConstituyente → Bool
  | .presidencia => true
  | .asamblea votos miembros => alMenos 2 3 votos miembros
  | .ciudadania firmas nacional exterior => (nacional + exterior) * 1200 ≤ firmas * 10000

/-- Con el registro sumado, es la regla del Art. 444 de la Constitución, también para la Asamblea. -/
theorem constituyente_como_art444 (f n x v m : Nat) :
    puedePedirConstituyente (.ciudadania f n x) = alcanza .asambleaConstituyente f (n + x) ∧
      puedePedirConstituyente (.asamblea v m) = asambleaPideConstituyente v m := ⟨rfl, rfl⟩

/-- El Art. 197 del Código de la Democracia solo nombra el registro nacional. Si no incluyera el
exterior, pediría menos firmas: con 13.000.000 y 400.000 electores, 48.000 menos. -/
theorem contar_el_exterior_sube_el_umbral :
    firmasNecesarias .asambleaConstituyente (13000000 + 400000)
      = firmasNecesarias .asambleaConstituyente 13000000 + 48000 := by decide

/-- Art. 24: la nueva Constitución se aprueba en referéndum "con la mitad más uno de los votos
válidos". Se lee como más de la mitad (I-17). -/
def apruebaNuevaConstitucion (si validos : Nat) : Bool := apruebaReferendum si validos

example : apruebaNuevaConstitucion 51 101 = true := by decide
example : apruebaNuevaConstitucion 50 100 = false := by decide

end LeyesEcuador.ParticipacionCiudadana
