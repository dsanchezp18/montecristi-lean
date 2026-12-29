import LeyesEcuador.Basico

/-!
# La publicidad mercantil (Código de Comercio, Arts. 22, 23 y 25 a 27)

Autor: Daniel Sánchez

Qué pasivo debe declararse al Registro Mercantil, en cuánto tiempo se inscriben los cambios y
cuándo un acto sin inscribir puede oponerse a un tercero. La copia es la de la última reforma del
13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-- Art. 22: se inscribe "La declaración sobre la existencia de pasivos con entidades que gozan de
jurisdicción coactiva que sobrepase el diez por ciento del capital declarado en la inscripción o en
sus modificaciones". -/
def pasivoCoactivoSeDeclara (pasivo capitalDeclarado : Centavos) : Bool :=
  decide (capitalDeclarado < 10 * pasivo)

/-- Justo el diez por ciento no se declara: el artículo pide que lo sobrepase. -/
example : pasivoCoactivoSeDeclara (usd 100) (usd 1000) = false := by decide
example : pasivoCoactivoSeDeclara (usd 101) (usd 1000) = true := by decide

/-- Art. 23: la comunicación de cambios "deberá efectuarse dentro de los siguientes treinta días de
haberse producido el hecho".

Art. 25: el registro de los actos del Art. 24 "deberá realizárselo dentro del plazo de treinta días
contados desde la generación del acto." -/
def plazoDeInscripcionMercantil : Nat := 30

def inscripcionATiempo (diasDesdeElHecho : Nat) : Bool :=
  decide (diasDesdeElHecho ≤ plazoDeInscripcionMercantil)

example : inscripcionATiempo 30 = true ∧ inscripcionATiempo 31 = false := by decide

/-- Art. 23: "En caso de que dicha notificación no se realice dentro del plazo previamente
referido, estos actos no serán oponibles frente a terceros."

Art. 26: mientras no se haya inscrito, el hecho "no podrá oponerse frente a un tercero, a no ser
que, por relaciones privadas entre el empresario y el tercero, éste último haya recibido aquella
información." La inscripción tardía vuelve oponible el acto desde que se inscribe (I-4002). -/
def actoOponibleATercero (inscrito terceroLoSabia : Bool) : Bool := inscrito || terceroLoSabia

/-- Art. 26: "siempre que se ocasione un daño a un tercero como consecuencia de la falta o tardía
inscripción, el comerciante o empresario deberá los daños ocasionados." -/
def debeDaniosPorInscripcion (hayDanio inscrito : Bool) (diasHastaInscribir : Nat) : Bool :=
  hayDanio && (!inscrito || !inscripcionATiempo diasHastaInscribir)

example : actoOponibleATercero false false = false := by decide
example : actoOponibleATercero false true = true := by decide
example : debeDaniosPorInscripcion true true 40 = true := by decide
example : debeDaniosPorInscripcion true true 30 = false := by decide

/-- Art. 27: cualquiera puede pedir la certificación de los datos públicos "y, dentro de un proceso
judicial o arbitral, la copia de los documentos que se hayan proporcionado como soporte de dichos
datos, siempre que sea autorizado por las partes." -/
def puedeObtener (pideSoportes dentroDeProceso autorizanLasPartes : Bool) : Bool :=
  !pideSoportes || (dentroDeProceso && autorizanLasPartes)

theorem certificacion_libre (p a : Bool) : puedeObtener false p a = true := rfl
example : puedeObtener true false true = false := by decide

end LeyesEcuador.CodigoComercio
