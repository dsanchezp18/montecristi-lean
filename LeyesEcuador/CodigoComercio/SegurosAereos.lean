/-!
# Los seguros aéreos obligatorios (Código de Comercio, Arts. 1330 y 1331)

Autor: Daniel Sánchez
-/

namespace LeyesEcuador.CodigoComercio.SegurosAereos

/-- Riesgos y aeronaves que nombra el Art. 1330. -/
structure Aeronave where
  llevaPasajerosOTripulantes : Bool
  /-- De transporte aéreo, de trabajos aéreos o privada. -/
  deServicioTrabajoOPrivada : Bool
  hipotecada : Bool
  extranjera : Bool
  deriving Repr, DecidableEq

structure Cobertura where
  pasajerosYTripulantes : Bool
  danosATerceros : Bool
  casco : Bool
  deriving Repr, DecidableEq

/-- Art. 1330: "Será obligatoria la contratación: del seguro por lesiones y muerte de pasajeros y
tripulantes; del de daños causados a terceros" y el de la aeronave destinada a transporte, trabajos
o uso privado, y el de las hipotecadas. -/
def cumple (a : Aeronave) (c : Cobertura) : Bool :=
  (!a.llevaPasajerosOTripulantes || c.pasajerosYTripulantes) && c.danosATerceros &&
    (!(a.deServicioTrabajoOPrivada || a.hipotecada) || c.casco)

/-- Art. 1331: "No se autorizará la circulación" sin seguros vigentes. En las extranjeras pueden
sustituirse por otras garantías "siempre que la ley de la nacionalidad de la aeronave así lo
autorice". -/
def puedeCircular (a : Aeronave) (c : Cobertura) (vigentes otrasGarantias
    loAutorizaSuLey : Bool) : Bool :=
  (cumple a c && vigentes) || (a.extranjera && otrasGarantias && loAutorizaSuLey)

/-- Sin seguro de daños a terceros no circula una aeronave nacional. -/
theorem sin_terceros_no_circula (a : Aeronave) (c : Cobertura) (v g l : Bool)
    (hn : a.extranjera = false) (ht : c.danosATerceros = false) :
    puedeCircular a c v g l = false := by
  simp [puedeCircular, cumple, hn, ht]

end LeyesEcuador.CodigoComercio.SegurosAereos
