import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.FuncionJudicial

/-!
# Directorio de la ANT, Consejo Consultivo y Comisión de Tránsito (LOTTTSV, Arts. 17 a 28, 235 y 235A)

Autor: Daniel Sánchez

Quién integra el Directorio de la Agencia Nacional de Tránsito (ANT) y cómo decide, quién puede
dirigir la ANT y la Comisión de Tránsito del Ecuador (CTE). La reforma del R.O.-7S. 380, 30-IX-2026,
llevó el Directorio de siete a ocho miembros.
-/

namespace LeyesEcuador.Transito

open Constitucion (mayoriaAbsoluta)

/-! ## Arts. 17 y 18: el Directorio -/

/-- Art. 18: los ocho miembros con voto, letras a) a h). Entre ellos, "El Ministro de Gobierno o su
delegado" y "Un representante designado por el Presidente de la República". -/
inductive MiembroDirectorio where
  | transporte
  | salud
  | educacion
  | seguridadCiudadana
  | gobierno
  | designadoPorElPresidente
  | gadMasDeUnMillon
  | gadMenosDeUnMillon
  deriving DecidableEq, Repr

def directorio : List MiembroDirectorio :=
  [.transporte, .salud, .educacion, .seguridadCiudadana, .gobierno, .designadoPorElPresidente,
    .gadMasDeUnMillon, .gadMenosDeUnMillon]

theorem directorio_completo (m : MiembroDirectorio) : m ∈ directorio := by cases m <;> decide

theorem directorio_ocho : directorio.length = 8 ∧ directorio.Nodup := by decide

/-- Art. 17: "Sus resoluciones se adoptarán por mayoría absoluta de votos. El Presidente tendrá voto
dirimente." La mayoría se cuenta sobre los votos emitidos y el voto del Presidente decide cuando la
mitad exacta está a favor (I-2201). -/
def resolucionAprobada (aFavor votos : Nat) (presidenteAFavor : Bool) : Bool :=
  mayoriaAbsoluta aFavor votos || (decide (0 < aFavor) && decide (aFavor * 2 = votos) && presidenteAFavor)

/-- Con los ocho votando hacen falta cinco, o cuatro con el Presidente. -/
theorem con_directorio_pleno (a : Nat) (p : Bool) :
    resolucionAprobada a 8 p = true ↔ 5 ≤ a ∨ (a = 4 ∧ p = true) := by
  cases p <;> simp [resolucionAprobada, mayoriaAbsoluta] <;> omega

/-- El voto dirimente solo cuenta si vota un número par de miembros. Con los siete miembros de antes
de la reforma, el Directorio pleno no podía empatar. -/
theorem dirimente_solo_con_votos_pares (a n : Nat) (h : n % 2 = 1) :
    resolucionAprobada a n true = resolucionAprobada a n false := by
  have : ¬ a * 2 = n := by omega
  simp [resolucionAprobada, this]

example : resolucionAprobada 4 8 true = true ∧ resolucionAprobada 4 8 false = false := by decide

/-- Art. 17: el Directorio "sesionará en forma ordinaria una vez al mes; y, extraordinariamente cuando
lo convoque su Presidente o a solicitud de al menos cuatro de sus miembros." -/
def sesionExtraordinaria (convocaElPresidente : Bool) (solicitantes : Nat) : Bool :=
  convocaElPresidente || decide (4 ≤ solicitantes)

/-- Los cuatro solicitantes eran mayoría de siete. De los ocho actuales son la mitad: pueden reunir al
Directorio pleno, pero no decidir sin el voto del Presidente. -/
theorem cuatro_convocan_pero_no_deciden :
    sesionExtraordinaria false 4 = true ∧ mayoriaAbsoluta 4 7 = true ∧
      resolucionAprobada 4 directorio.length false = false := by decide

/-- El asiento que representa a un gobierno autónomo descentralizado (GAD) en el Directorio.

Art. 18, letra g): "Un representante por los Gobiernos Autónomos Descentralizados Regionales,
Metropolitanos y Municipales que tengan más de un millón de habitantes".

Art. 18, letra h): "Un representante por los Gobiernos Autónomos Descentralizados Regionales, y
Municipales que tengan menos de un millón de habitantes." La letra h) no nombra a los metropolitanos y
ninguna cubre el millón exacto (I-2202). -/
def asientoDelGAD (metropolitano : Bool) (habitantes : Nat) : Option MiembroDirectorio :=
  if 1000000 < habitantes then some .gadMasDeUnMillon
  else if habitantes < 1000000 && !metropolitano then some .gadMenosDeUnMillon
  else none

/-- Quedan sin asiento el GAD de un millón exacto y el metropolitano que no pase del millón. -/
theorem gad_sin_asiento (m : Bool) (n : Nat) :
    asientoDelGAD m n = none ↔ n = 1000000 ∨ (m = true ∧ n < 1000000) := by
  cases m <;> simp only [asientoDelGAD] <;> split <;> simp <;> omega

/-! ## Arts. 24 a 27A: Consejo Consultivo y Mesa Técnica -/

/-- Art. 25: delegados del Consejo Consultivo por letra. La letra g) da dos: "Un delegado permanente de
las escuelas de conducción profesionales y un delegado permanente por las escuelas de conducción no
profesionales". -/
def delegadosConsejoConsultivo : List Nat := [1, 1, 1, 1, 1, 1, 2, 1]

example : delegadosConsejoConsultivo.sum = 9 := by decide

/-- Art. 27: "De entre los miembros del Directorio de la Agencia Nacional de Regulación y Control del
Transporte Terrestre, Tránsito y Seguridad Vial se designará por mayoría simple de sus integrantes al
presidente(a) y secretario(a) de este cuerpo colegiado." El candidato tiene que ser miembro del
Directorio y votan los integrantes del Directorio. La mayoría se cuenta sobre los integrantes, no sobre
los votos emitidos: más de la mitad (I-2203). -/
def presideElConsejoConsultivo (esMiembroDelDirectorio : Bool) (aFavor integrantes : Nat) : Bool :=
  esMiembroDelDirectorio && mayoriaAbsoluta aFavor integrantes

/-- Con los ocho integrantes del Directorio hacen falta cinco votos, aunque alguien se abstenga. -/
example : presideElConsejoConsultivo true 4 8 = false ∧ presideElConsejoConsultivo true 5 8 = true := by
  decide

/-- Un delegado del Consejo Consultivo que no esté en el Directorio no puede presidirlo, aunque lo
apoyen todos. -/
theorem delegado_no_preside (aFavor integrantes : Nat) :
    presideElConsejoConsultivo false aFavor integrantes = false := rfl

/-- Reuniones al año.

Art. 24: el Presidente del Consejo Consultivo "lo convocará mensualmente de manera obligatoria."

Art. 27A: "La Mesa Técnica sesionará ordinariamente de manera bimensual." Bimensual es dos veces al
mes; cada dos meses es bimestral (I-2204). -/
def sesionesAnualesConsejoConsultivo : Nat := 12

def sesionesAnualesMesaTecnica : Nat := 2 * 12

/-! ## Arts. 28, 235 y 235A: directores ejecutivos -/

/-- Quien integra la terna para Director Ejecutivo. -/
structure Postulante where
  ecuatoriano : Bool
  derechosDeParticipacion : Bool
  tituloTercerNivel : Bool
  /-- Años de experiencia profesional en transporte, tránsito, seguridad vial o áreas afines. -/
  aniosExperiencia : Nat
  aniosNivelDirectivo : Nat
  conflictoDeIntereses : Bool
  deriving DecidableEq, Repr

/-- Art. 28, número 3: "Tener título profesional de tercer nivel; y, acreditar experiencia profesional
relacionada o afín en materia de transporte terrestre".

Art. 28, número 4: "Acreditar experiencia en niveles directivos de al menos cuatro años."

Art. 28, número 5: "No encontrarse incurso en conflicto de intereses, directo o indirecto, real o
potencial". -/
def aptoParaLaANT (p : Postulante) : Bool :=
  p.ecuatoriano && p.derechosDeParticipacion && p.tituloTercerNivel &&
    decide (0 < p.aniosExperiencia) && decide (4 ≤ p.aniosNivelDirectivo) && !p.conflictoDeIntereses

/-- Art. 235A, número 3: "Tener título profesional de al menos tercer nivel y experiencia profesional de
tres años en el área del transporte terrestre, tránsito o seguridad vial".

Art. 235A: "El Subdirector Ejecutivo de la Comisión de Tránsito del Ecuador, deberá cumplir con los
mismos requisitos exigidos para el Director Ejecutivo." -/
def aptoParaLaCTE (p : Postulante) : Bool :=
  p.ecuatoriano && p.derechosDeParticipacion && p.tituloTercerNivel &&
    decide (3 ≤ p.aniosExperiencia) && decide (4 ≤ p.aniosNivelDirectivo)

/-- La reforma de 2026 quitó los tres años de experiencia en el Art. 28 y los dejó en el Art. 235A: con
un año se puede dirigir la ANT, pero no la CTE. -/
theorem un_anio_basta_solo_en_la_ANT :
    aptoParaLaANT ⟨true, true, true, 1, 4, false⟩ = true ∧
      aptoParaLaCTE ⟨true, true, true, 1, 4, false⟩ = false := by decide

/-- Con tres años de experiencia y sin conflicto de intereses, los dos cargos piden lo mismo. -/
theorem con_tres_anios_coinciden (p : Postulante) (h : 3 ≤ p.aniosExperiencia)
    (c : p.conflictoDeIntereses = false) : aptoParaLaANT p = aptoParaLaCTE p := by
  have h0 : 0 < p.aniosExperiencia := by omega
  simp [aptoParaLaANT, aptoParaLaCTE, h, h0, c]

/-- Art. 28: el régimen de incompatibilidades rige "mientras ejerza sus funciones y hasta dos años
después de haberlas concluido". Días desde que dejó el cargo; un año tiene 365 días (I-02). -/
def incompatibilidadVigente (enFunciones : Bool) (diasDesdeElCese : Nat) : Bool :=
  enFunciones || decide (diasDesdeElCese ≤ 2 * 365)

/-- Art. 235: el Directorio de la CTE tiene cinco miembros. El quinto es "El Presidente del Consejo
Consultivo de Transporte Terrestre, Tránsito y Seguridad Vial." -/
def miembrosDirectorioCTE : Nat := 5

/-- Tres de los cinco asientos de la CTE están ligados a la ANT, y tres son mayoría absoluta.

Art. 235, número 1: preside "El Ministro del ramo o su delegado permanente". Sea el de transporte o el de
seguridad ciudadana, al que la CTE está adscrita, es también miembro del Directorio de la ANT (Art. 18).

Art. 235, número 2: el segundo es "Un delegado permanente del Director Ejecutivo de la Agencia Nacional".

El quinto, el presidente del Consejo Consultivo, sale del Directorio de la ANT (Art. 27, I-2203). -/
theorem tres_asientos_son_mayoria : mayoriaAbsoluta 3 miembrosDirectorioCTE = true := by decide

end LeyesEcuador.Transito
