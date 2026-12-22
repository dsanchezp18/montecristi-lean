import LeyesEcuador.Constitucion.DerechosPoliticos
import LeyesEcuador.CodigoDemocracia.CdFinanciamientoYContencioso
import LeyesEcuador.CodigoDemocracia.Candidaturas
import LeyesEcuador.CodigoDemocracia.CdJuntasYEscrutinio

/-!
# Afiliación, alianzas, democracia interna y oposición (Código de la Democracia)

Autor: Daniel Sánchez

Reglas de los Arts. 309, 310, 321, 323, 325, 326, 330 a 332, 334, 335, 342 a 345,
348, 350, 352, 384.1, 388 y 391.

Varias repiten la Constitución (Arts. 63, 108, 109, 114 y 124) y se prueban
iguales a ella. Los plazos se reciben ya contados en días (I-1006).
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Arts. 309, 334, 335 y 342: afiliados y adherentes -/

/-- Art. 309: los miembros de la fuerza pública "no podrán formar ni participar en
organizaciones políticas, mientras se encuentren en servicio activo." -/
def puedeParticiparEnOrganizacion (fuerzaPublicaEnServicioActivo : Bool) : Bool :=
  !fuerzaPublicaEnServicioActivo

/-- Es el caso de la fuerza pública en el Art. 340: quien está en servicio no
puede estar afiliado. -/
theorem art309_como_art340 (activo : Bool) :
    puedeParticiparEnOrganizacion activo = puedeEjercerElCargo activo true := by
  cases activo <;> rfl

/-- Art. 334: "Los ciudadanos y ciudadanas con derecho al sufragio pueden afiliarse"
a un partido si cumplen "con los requisitos que establezca el estatuto." -/
def puedeAfiliarse (derechoAlSufragio cumpleEstatuto fuerzaPublicaEnServicioActivo : Bool) :
    Bool :=
  derechoAlSufragio && cumpleEstatuto
    && puedeParticiparEnOrganizacion fuerzaPublicaEnServicioActivo

/-- Art. 334: los adherentes permanentes "deberán presentar una declaración de no
pertenecer a otro movimiento o partido político, además de cumplir con los
requisitos que establezca su régimen orgánico." -/
def puedeSerAdherentePermanente (declaraNoPertenecerAOtra cumpleRegimenOrganico : Bool) : Bool :=
  declaraNoPertenecerAOtra && cumpleRegimenOrganico

/-- Hechos que dan o quitan la calidad de afiliado o adherente permanente. -/
structure VidaDeLaAfiliacion where
  inscrito : Bool
  renuncio : Bool
  expulsado : Bool
  organizacionExtinta : Bool
  deriving Repr, DecidableEq

/-- Art. 335: la calidad "se adquiere con la inscripción en el registro
correspondiente de la organización política." Art. 342: se pierde "por
desafiliación o renuncia, por expulsión o por la extinción de la organización
política." -/
def esAfiliado (v : VidaDeLaAfiliacion) : Bool :=
  v.inscrito && !(v.renuncio || v.expulsado || v.organizacionExtinta)

example : esAfiliado ⟨true, false, false, false⟩ = true := by decide

/-- Si la organización se extingue nadie sigue afiliado a ella. -/
theorem extinta_sin_afiliados (i r e : Bool) : esAfiliado ⟨i, r, e, true⟩ = false := by
  cases i <;> cases r <;> cases e <;> rfl

/-! ## Arts. 310, 325 y 326: ámbito, alianzas y fusiones -/

/-- Organización según el ámbito en que se inscribió. Las jurisdicciones llevan un
número. -/
inductive AmbitoDeLaOrganizacion where
  | nacional
  | movimientoLocal (jurisdiccion : Nat)
  deriving Repr, DecidableEq

/-- Art. 310: los partidos presentan candidaturas "de cualquier dignidad en
cualquier nivel de gobierno"; los movimientos locales, "únicamente para elecciones
de la jurisdicción a la que correspondan." -/
def puedePostularEn (a : AmbitoDeLaOrganizacion) (jurisdiccion : Nat) : Bool :=
  match a with
  | .nacional => true
  | .movimientoLocal j => j == jurisdiccion

/-- Art. 325: "Dos o más organizaciones políticas de cualquier tipo pueden formar
alianzas", registradas "hasta quince días antes del inicio del período de
inscripción de candidaturas." -/
def alianzaRegistrable (organizaciones diasAntesDeInscripciones : Nat) : Bool :=
  2 ≤ organizaciones && 15 ≤ diasAntesDeInscripciones

/-- Art. 325: no hay "prórroga del acuerdo de alianza a otros procesos electorales
que no consten expresamente señalados en dicho acuerdo." -/
def alianzaRigeEn (procesosDelAcuerdo : List Nat) (proceso : Nat) : Bool :=
  procesosDelAcuerdo.contains proceso

example : alianzaRigeEn [2027] 2029 = false := by decide

/-- Resultado de una fusión. -/
inductive TipoDeFusion where
  /-- Crea una organización nueva. -/
  | nueva (id : Nat)
  /-- Mantiene la vigencia de una de las firmantes. -/
  | mantiene (id : Nat)
  deriving Repr, DecidableEq

/-- Art. 326: la fusión que crea una organización "cancelará el registro de las
organizaciones firmantes del acuerdo"; si mantiene una, esta asume los afiliados de
las demás, "en cuyo caso se cancelará la inscripción de estos últimos." Registro
después de la fusión. -/
def registroTrasFusion (inscritas firmantes : List Nat) : TipoDeFusion → List Nat
  | .nueva n => n :: inscritas.filter fun o => !firmantes.contains o
  | .mantiene k => inscritas.filter fun o => o == k || !firmantes.contains o

example : registroTrasFusion [1, 2, 3, 4] [2, 3] (.nueva 9) = [9, 1, 4] := by decide
example : registroTrasFusion [1, 2, 3, 4] [2, 3] (.mantiene 2) = [1, 2, 4] := by decide

/-- Una firmante que no es la que se mantiene sale del registro. -/
theorem firmante_absorbida_sale (inscritas firmantes : List Nat) (k o : Nat)
    (hf : o ∈ firmantes) (hk : o ≠ k) :
    o ∉ registroTrasFusion inscritas firmantes (.mantiene k) := by
  simp [registroTrasFusion, hf, hk]

/-! ## Arts. 330 a 332: derechos, obligaciones y estructura -/

/-- Art. 330, numeral 3: las organizaciones pueden formar bancada "si cuentan con
un número de asambleístas que represente al menos el diez por ciento de los
miembros de la Asamblea Nacional". -/
def bancadaArt330 (asambleistas miembros : Nat) : Bool := alMenos 1 10 asambleistas miembros

/-- Es la regla del Art. 124 de la Constitución. -/
theorem art330_es_art124 (a m : Nat) : bancadaArt330 a m = puedeFormarBancada a m := rfl

/-- Art. 331, numeral 13: las organizaciones que reciben el fondo destinan "al
menos el cincuenta por ciento de los recursos recibidos para la formación y
capacitación"; el resto va "a publicaciones, investigaciones, o el funcionamiento
institucional", y "no destinarán más de treinta por ciento de los recursos
recibidos para funcionamiento institucional". -/
def destinoDelFondoArt331 (recibido formacion publicaciones funcionamiento : Centavos) : Bool :=
  alMenos 1 2 formacion recibido && funcionamiento * 10 ≤ recibido * 3
    && formacion + publicaciones + funcionamiento == recibido

/-- Lo que cumple el Art. 331 cumple también el Art. 355. -/
theorem art331_cumple_art355 (r f p i : Nat) (h : destinoDelFondoArt331 r f p i = true) :
    usoDelFondoValido r f i = true := by
  simp only [destinoDelFondoArt331, usoDelFondoValido, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at *
  refine ⟨h.1, ?_⟩
  have h2 : @Eq Nat (f + p + i) r := h.2
  show @LE.le Nat _ (f + i) r
  omega

/-- Quien gasta el 30 % en funcionamiento y el 50 % en formación debe dejar un
20 % para publicaciones e investigaciones. -/
example : destinoDelFondoArt331 (usd 1000) (usd 500) (usd 200) (usd 300) = true ∧
    destinoDelFondoArt331 (usd 1000) (usd 500) 0 (usd 500) = false := by decide

/-- Art. 331, numeral 15: las directivas incluyen "al menos un veinticinco por
ciento de jóvenes". -/
def jovenesEnLaDirectiva (jovenes total : Nat) : Bool := alMenos 1 4 jovenes total

/-- Es la cuota de jóvenes de las listas (Art. 99). -/
theorem directiva_como_lista (j t : Nat) : jovenesEnLaDirectiva j t = cuotaJovenesArt99 j t := rfl

/-- Art. 332: los partidos tienen una organización "que comprenderá al menos al
cincuenta por ciento de las provincias del país, dos de las cuales deberán
corresponder a las tres de mayor población." -/
def organizacionArt332 (provinciasConOrganizacion provincias : Nat) (dosDeLasTresMayores : Bool) :
    Bool :=
  alMenos 1 2 provinciasConOrganizacion provincias && dosDeLasTresMayores

/-- Repite el Art. 109 de la Constitución, como el Art. 319 para las directivas. -/
theorem art332_es_art109 (p t : Nat) (c : Bool) :
    organizacionArt332 p t c = organizacionNacional p t c ∧
      organizacionArt332 p t c = directivasArt319 p t c := ⟨rfl, rfl⟩

/-! ## Arts. 321, 323 y 343: directivas -/

/-- Art. 321, numeral 5, para los partidos, y Art. 323, numeral 5, para los
movimientos: "Los directivos podrán ser reelegidos una sola vez, inmediatamente o
no." `veces` cuenta todas las elecciones para el cargo. -/
def puedeReelegirseDirectivo (veces : Nat) : Bool := veces ≤ 1

theorem directivo_como_art114 (n : Nat) :
    puedeReelegirseDirectivo n = puedeReelegirseArt114 n := rfl

/-- El Art. 349 limita la reelección consecutiva; los Arts. 321 y 323, cualquiera.
Quien cumple el límite de estos cumple el del Art. 349, porque los períodos
consecutivos son parte de los ejercidos. Se aplica el más estricto (I-1030). -/
theorem art321_incluye_art349 (veces consecutivos : Nat) (hc : consecutivos ≤ veces)
    (h : puedeReelegirseDirectivo veces = true) : puedeReelegirseInterna consecutivos = true := by
  simp only [puedeReelegirseDirectivo, puedeReelegirseInterna, decide_eq_true_eq] at *
  omega

/-- Dos períodos separados: el Art. 349 solo no impediría un tercero; el Art. 321,
sí. -/
example : puedeReelegirseInterna 0 = true ∧ puedeReelegirseDirectivo 2 = false := by decide

/-- Art. 343: las organizaciones garantizan la "conformación paritaria entre mujeres
y hombres en sus directivas." Es la regla del Art. 108 de la Constitución. -/
def directivaArt343 (d : List Constitucion.Sexo) : Bool := directivaParitaria d

example : directivaArt343 [.mujer, .hombre, .mujer] = true ∧
    directivaArt343 [.hombre, .hombre, .mujer, .hombre] = false := by decide

/-! ## Arts. 344, 345, 348, 350 y 352: elecciones internas -/

/-- Art. 344: el órgano electoral central está "conformado por un mínimo de tres
miembros". -/
def organoElectoralCentralValido (miembros : Nat) : Bool := 3 ≤ miembros

/-- Art. 345: pueden pedir asistencia técnica o auditoría la dirección, el órgano
electoral central "o un mínimo de diez por ciento de afiliados o adherentes
permanentes". Es el respaldo que pide la revocatoria interna (Art. 338). -/
def afiliadosPidenAuditoria (firmantes registrados : Nat) : Bool :=
  alMenos 1 10 firmantes registrados

/-- Art. 345: las elecciones internas se hacen "en un periodo de quince días que
inicia sesenta días previos a la fecha de cierre de la fase de inscripción de
candidaturas". Son los días 60 a 46 antes del cierre (I-1031). -/
def enPeriodoDePrimarias (diasAntesDelCierre : Nat) : Bool :=
  45 < diasAntesDelCierre && diasAntesDelCierre ≤ 60

/-- El período tiene quince días. -/
theorem quince_dias_de_primarias :
    ((List.range 100).filter enPeriodoDePrimarias).length = 15 := by decide

/-- Quien renunció a su organización con los noventa días del Art. 336 lo hizo
antes de que empezaran las primarias. -/
theorem renuncia_antes_de_primarias (renuncia primaria : Nat)
    (h : puedePostularPorOtra true renuncia false = true)
    (hp : enPeriodoDePrimarias primaria = true) : primaria + 30 ≤ renuncia := by
  simp only [puedePostularPorOtra, enPeriodoDePrimarias, Bool.true_and, Bool.or_false,
    Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Art. 348, numeral 3: las elecciones representativas se hacen "a través de
órganos internos que representen al menos el 0.5% de los afiliados o adherentes
permanentes de la organización política". -/
def organoRepresentativoValido (representados registrados : Nat) : Bool :=
  alMenos 1 200 representados registrados

/-- Art. 348: en las primarias abiertas vota además "toda persona en goce de
derechos políticos que sea mayor de 16 años." Los extranjeros, "siempre que hayan
residido legalmente en el país al menos cinco años." Quien ya cumplió 16 años
vota, como en el registro electoral del Art. 78 (I-1032). -/
def votaEnPrimariaAbierta (enGoceDeDerechos : Bool) (edad : Nat) (ecuatoriano : Bool)
    (aniosResidenciaLegal : Nat) : Bool :=
  enGoceDeDerechos && enEdadDelRegistro edad
    && (ecuatoriano || tieneVotoExtranjero aniosResidenciaLegal)

example : votaEnPrimariaAbierta true 16 true 0 = true ∧
    votaEnPrimariaAbierta true 30 false 4 = false ∧
    votaEnPrimariaAbierta true 30 false 5 = true := by decide

/-- Art. 348: los padrones "serán publicados cuarenta y cinco días antes de la
elección para permitir su verificación y se cierra treinta días antes del proceso
electoral." -/
def padronInternoVerificable (diasAntesDeLaEleccion : Nat) : Bool :=
  30 ≤ diasAntesDeLaEleccion && diasAntesDeLaEleccion ≤ 45

/-- Art. 350: los precandidatos contratan propaganda "sólo si existe un acuerdo
unánime entre ellos de tal forma que ninguna precandidatura se perjudique." -/
def precandidatosPuedenContratar (aceptan : List Bool) : Bool := aceptan.all id

theorem uno_se_opone (l : List Bool) (h : false ∈ l) : precandidatosPuedenContratar l = false := by
  simp only [precandidatosPuedenContratar, List.all_eq_false]
  exact ⟨false, h, by simp⟩

/-- Art. 352, numeral 3: las campañas internas "no podrán gastar más de un 15% del
monto máximo asignado para cada dignidad. Si supera este monto, se imputará el
excedente al gasto de la campaña electoral de la dignidad correspondiente." Lo que
se imputa a la campaña electoral. -/
def excedenteDePrimarias (gastoInterno montoMaximo : Centavos) : Centavos :=
  gastoInterno - porcentaje 15 montoMaximo

/-- Con un máximo de US$ 100.000, gastar US$ 18.000 en la primaria quita US$ 3.000
al límite de la campaña. -/
example : excedenteDePrimarias (usd 18000) (usd 100000) = usd 3000 ∧
    excedenteDePrimarias (usd 15000) (usd 100000) = 0 := by decide

/-! ## Arts. 384.1, 388 y 391: consejos consultivos y oposición -/

/-- Art. 384.1: el Consejo Nacional Electoral convoca a los consejos consultivos
"obligatoriamente al menos una vez al inicio de cada proceso electoral." -/
def consejosConsultivosConvocados (convocatoriasAlInicio : Nat) : Bool :=
  1 ≤ convocatoriasAlInicio

/-- Fuero de una persona. -/
inductive FueroPersonal where
  | corteProvincial
  | corteNacional
  deriving Repr, DecidableEq

/-- Art. 388: los voceros de la oposición "gozarán de fuero de Corte Provincial de
Justicia, si no tuvieren otro especial." -/
def fueroDelVocero (fueroEspecial : Option FueroPersonal) : FueroPersonal :=
  fueroEspecial.getD .corteProvincial

example : fueroDelVocero none = .corteProvincial ∧
    fueroDelVocero (some .corteNacional) = .corteNacional := by decide

/-- Art. 391: el Presidente interviene directamente o por un delegado "que no podrá
ser de rango inferior a Ministro", y las partes contraargumentan "siempre por
igual tiempo." -/
def rondaDeDialogoValida (vaElPresidente delegadoDesdeMinistro : Bool)
    (minutosOposicion minutosAutoridad : Nat) : Bool :=
  (vaElPresidente || delegadoDesdeMinistro) && minutosOposicion == minutosAutoridad

end LeyesEcuador.CodigoDemocracia
