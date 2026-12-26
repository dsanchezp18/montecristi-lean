import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.COGEP.Terminos

/-!
# Concentraciones económicas (LORCPM, Arts. 6, 14 a 19, 21, 23 y 24)

Autor: Daniel Sánchez

Qué operaciones hay que notificar antes de ejecutarlas, cuándo decide la Superintendencia y qué pasa
si calla. El umbral de volumen de negocios lo fija la Junta de Regulación en remuneraciones básicas
unificadas: la ley no da el número y aquí es un dato. El de la cuota de mercado (30 %) sí está en la
ley.

Los días se numeran desde un lunes, que es el día 0, como en `COGEP/Terminos.lean`. Las cuotas van
en puntos básicos (30 % = 3000) y los montos en centavos.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

open COGEP (Calendario semanaHabil enPlazo enTermino)

/-! ## Arts. 6 y 17: volumen de negocios -/

/-- Art. 6: el volumen de negocios es "la cuantía resultante de la venta de productos y de la
prestación de servicios realizados por los mismos, durante el último ejercicio que corresponda a sus
actividades ordinarias, previa deducción del impuesto sobre el valor agregado y de otros impuestos
al consumidor final directamente relacionados con el negocio." -/
def volumenDeNegocios (ventas iva otrosImpuestosAlConsumidor : Nat) : Nat :=
  ventas - iva - otrosImpuestosAlConsumidor

/-- Lo que una empresa tiene sobre otra, en puntos básicos y en miembros de sus órganos. -/
structure Participacion where
  capital : Nat
  votos : Nat
  miembrosQueDesigna : Nat
  miembrosDelOrgano : Nat
  derechoADirigir : Bool
  deriving DecidableEq, Repr

/-- Art. 17, literal b): dispone de otra empresa quien tiene uno de estos derechos: "De más de la
mitad del capital suscrito y pagado"; "Del poder de ejercer más de la mitad de los derechos de
voto"; "Del poder de designar más de la mitad de los miembros de los órganos de administración,
vigilancia o representación legal"; o "Del derecho a dirigir las actividades de la empresa u
operador económico." -/
def disponeDe (p : Participacion) : Bool :=
  decide (5000 < p.capital) || decide (5000 < p.votos) ||
    decide (p.miembrosDelOrgano < 2 * p.miembrosQueDesigna) || p.derechoADirigir

/-- La mitad exacta no basta; un punto básico más, sí. -/
example : disponeDe ⟨5000, 5000, 2, 4, false⟩ = false ∧
    disponeDe ⟨5001, 0, 0, 4, false⟩ = true ∧ disponeDe ⟨0, 0, 3, 5, false⟩ = true := by decide

/-- Relación de una empresa con el operador afectado, según los literales del Art. 17. -/
inductive Vinculo where
  /-- Art. 17, literal a): "La empresa u operador económico en cuestión." -/
  | propia
  /-- b) Empresas de las que dispone, directa o indirectamente. -/
  | controlada
  /-- c) Empresas que disponen de una empresa involucrada. -/
  | controlante
  /-- d) Otras empresas de las que dispone una controlante. -/
  | hermana
  /-- e) Empresas de las que varias de las anteriores disponen en conjunto. -/
  | conjunta
  /-- Sin ninguno de esos vínculos. -/
  | ajena
  deriving DecidableEq, Repr

/-- Art. 17: "Para el cálculo del volumen de negocios total del operador económico afectado, se
sumarán los volúmenes de negocios de las empresas u operadores económicos siguientes", los de los
literales a) a e). -/
def volumenDelGrupo : List (Vinculo × Nat) → Nat
  | [] => 0
  | (v, monto) :: resto => (if v = .ajena then 0 else monto) + volumenDelGrupo resto

/-- Una empresa ajena no cambia la suma; una vinculada nunca la baja. -/
theorem volumenDelGrupo_mono (v : Vinculo) (m : Nat) (l : List (Vinculo × Nat)) :
    volumenDelGrupo l ≤ volumenDelGrupo ((v, m) :: l) := by
  simp only [volumenDelGrupo]
  omega

example : volumenDelGrupo [(.propia, 100), (.controlada, 40), (.hermana, 60), (.ajena, 500)] = 200 :=
  by decide

/-! ## Art. 14: qué es una concentración -/

/-- Actos del Art. 14. -/
inductive ActoDeConcentracion where
  /-- a) "La fusión entre empresas u operadores económicos." -/
  | fusion
  /-- b) "La transferencia de la totalidad de los efectos de un comerciante." -/
  | transferenciaTotal
  /-- c) Adquisición de acciones, participaciones o deuda convertible. -/
  | adquisicionDeAcciones
  /-- d) "La vinculación mediante administración común." -/
  | administracionComun
  /-- e) Otro acuerdo que transfiera activos o dé el control. -/
  | otroAcuerdo
  deriving DecidableEq, Repr

/-- Art. 14: hay concentración por el "cambio o toma de control de una o varias empresas u
operadores económicos, a través de la realización de actos" de la lista. La compra de acciones
cuenta "cuando tal adquisición otorgue al adquirente el control de, o la influencia sustancial sobre
la misma." El literal e) alcanza también al acto que "transfiera en forma fáctica o jurídica a una
persona o grupo económico los activos de un operador económico". -/
def esConcentracion (acto : ActoDeConcentracion) (cambiaElControl influenciaSustancial
    transfiereActivos : Bool) : Bool :=
  match acto with
  | .adquisicionDeAcciones => cambiaElControl || influenciaSustancial
  | .otroAcuerdo => cambiaElControl || influenciaSustancial || transfiereActivos
  | _ => cambiaElControl

/-- Comprar un paquete de acciones que no da control ni influencia no es una concentración. -/
example : esConcentracion .adquisicionDeAcciones false false false = false := by decide

/-! ## Arts. 16 y 19: cuándo hay que notificar -/

/-- Art. 16, literal a): "Que el volumen de negocios total en el Ecuador del conjunto de los
partícipes supere, en el ejercicio contable anterior a la operación, el monto que en Remuneraciones
Básicas Unificadas vigentes haya establecido la Junta de Regulación." `rbu` es la remuneración
vigente al concluir el acuerdo (I-3005). Igualar el monto no es superarlo. -/
def superaElUmbral (montoEnRBU rbu volumenConjunto : Nat) : Bool :=
  decide (montoEnRBU * rbu < volumenConjunto)

/-- Art. 16, literal b): operadores "que se dediquen a la misma actividad económica, y que como
consecuencia de la concentración se adquiera o se incremente una cuota igual o superior al 30 por
ciento del mercado relevante". Se mira la cuota que resulta, si la operación la aumenta (I-3006). -/
def cuotaObligaANotificar (mismaActividad : Bool) (cuotaAntes cuotaDespues : Nat) : Bool :=
  mismaActividad && decide (cuotaAntes < cuotaDespues) && decide (3000 ≤ cuotaDespues)

/-- Con 30 % exacto se notifica; con 29,99 % no. Quien ya tenía 35 % y sube a 36 % notifica. -/
example : cuotaObligaANotificar true 2000 3000 = true ∧
    cuotaObligaANotificar true 2000 2999 = false ∧
    cuotaObligaANotificar true 3500 3600 = true := by decide

/-- Lo que se necesita para saber si una operación se notifica. -/
structure Operacion where
  volumenConjunto : Nat
  mismaActividad : Bool
  cuotaAntes : Nat
  cuotaDespues : Nat
  /-- Solo se adquieren acciones sin derecho a voto, o títulos convertibles en ellas. -/
  soloAccionesSinVoto : Bool
  /-- La empresa adquirida está liquidada. -/
  liquidada : Bool
  /-- Años que la adquirida lleva sin registrar actividad en el país. -/
  aniosSinActividad : Nat
  deriving DecidableEq, Repr

/-- Art. 19: están exentas de la notificación obligatoria "Las adquisiciones de acciones sin derecho
a voto, o de bonos, obligaciones o cualquier título convertible en acciones sin derecho a voto" y
las "Adquisiciones de empresas o de operadores económicos liquidados o aquellos que no hayan
registrado actividad en el país en los últimos tres años." -/
def exentaDeNotificar (o : Operacion) : Bool :=
  o.soloAccionesSinVoto || o.liquidada || decide (3 ≤ o.aniosSinActividad)

/-- Art. 16: deben notificar los operadores "siempre que se cumpla una de las siguientes
condiciones", la del volumen o la de la cuota. El Art. 19 pone las operaciones exentas. -/
def notificacionObligatoria (montoEnRBU rbu : Nat) (o : Operacion) : Bool :=
  !exentaDeNotificar o && (superaElUmbral montoEnRBU rbu o.volumenConjunto ||
    cuotaObligaANotificar o.mismaActividad o.cuotaAntes o.cuotaDespues)

/-- Si la Junta sube el monto, ninguna operación nueva queda obligada. -/
theorem subir_el_monto_no_obliga_a_mas {m₁ m₂ rbu : Nat} (h : m₁ ≤ m₂) (o : Operacion)
    (hn : notificacionObligatoria m₂ rbu o = true) : notificacionObligatoria m₁ rbu o = true := by
  have hm : m₁ * rbu ≤ m₂ * rbu := Nat.mul_le_mul_right rbu h
  simp only [notificacionObligatoria, superaElUmbral, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at *
  refine ⟨hn.1, hn.2.imp (fun hv => ?_) id⟩
  omega

/-- Con un monto de ejemplo de 1.000 remuneraciones y el salario básico de 2026 (US$ 482), un
volumen conjunto de US$ 482.000 exactos no obliga; un centavo más, sí. El monto real lo fija la
Junta. -/
example :
    (Acuerdos.salarioBasico 2026).map (fun rbu =>
      (notificacionObligatoria 1000 rbu ⟨usd 482000, false, 0, 0, false, false, 0⟩,
        notificacionObligatoria 1000 rbu ⟨usd 482000 + 1, false, 0, 0, false, false, 0⟩)) =
      some (false, true) := by decide

/-- Una operación por encima de los dos umbrales queda exenta si la empresa lleva tres años sin
actividad en el país. -/
example : notificacionObligatoria 1000 (usd 482) ⟨usd 900000, true, 1000, 5000, false, false, 3⟩ =
      false ∧
    notificacionObligatoria 1000 (usd 482) ⟨usd 900000, true, 1000, 5000, false, false, 2⟩ = true :=
  by decide

/-- Trámite que le toca a una operación. -/
inductive Tramite where
  /-- Necesita autorización antes de ejecutarse. -/
  | autorizacionPrevia
  /-- La Superintendencia pidió que se la notifique, sin que necesite autorización. -/
  | notificacionInformativa
  /-- No se notifica. -/
  | ninguno
  deriving DecidableEq, Repr

/-- Art. 16: si no se cumplen las condiciones, "no se requerirá autorización por parte de la
Superintendencia de Competencia Económica. Sin embargo, la Superintendencia de Competencia Económica
podrá solicitar de oficio o a petición de parte que los operadores económicos involucrados en una
operación de concentración la notifiquen". Esa notificación es la de "carácter informativo" del
Art. 21. También se puede pedir a una operación exenta por el Art. 19 (I-3030). -/
def tramiteDe (montoEnRBU rbu : Nat) (o : Operacion) (laSCELaPide : Bool) : Tramite :=
  if notificacionObligatoria montoEnRBU rbu o then .autorizacionPrevia
  else if laSCELaPide then .notificacionInformativa
  else .ninguno

/-- Art. 16: las operaciones que necesitan autorización "deberán ser notificadas para su examen
previo, en el plazo de 8 días contados a partir de la fecha de la conclusión del acuerdo". Es un
plazo: corren todos los días (I-3007). -/
def notificadaATiempo (conclusionDelAcuerdo dia : Nat) : Bool := enPlazo 8 conclusionDelAcuerdo dia

/-- Acuerdo concluido un viernes (día 4): el sábado de la semana siguiente (día 12) es el último. -/
example : notificadaATiempo 4 12 = true ∧ notificadaATiempo 4 13 = false := by decide

/-- La notificación del mismo día en que se concluye el acuerdo está a tiempo. -/
example : notificadaATiempo 4 4 = true := by decide

/-! ## Arts. 21 y 23: decisión y silencio -/

/-- Art. 21: la Superintendencia "deberá decidir dentro del término de sesenta (60) días calendario
de presentada la solicitud y documentación respectiva". Y "El término establecido en este artículo
podrá ser prorrogado por una sola vez, hasta por sesenta (60) días término adicionales, si las
circunstancias del examen lo requieren."

Los primeros sesenta días son de calendario y los de la prórroga, hábiles (I-3008). `prorroga` son
los días concedidos; más de sesenta valen sesenta. -/
def aTiempoDeDecidir (cal : Calendario) (presentacion prorroga dia : Nat) : Bool :=
  enPlazo 60 presentacion dia || enTermino cal (min prorroga 60) (presentacion + 60) dia

/-- Art. 23: "Transcurrido el término previsto en el artículo 21 sin que se haya emitido la
resolución correspondiente, la operación se tendrá por autorizada tácitamente." No alcanza a las
notificaciones informativas, que el Art. 21 deja fuera. `resolucion` es el día en que se emitió la
resolución, si se emitió: la que sale vencido el término no borra la autorización tácita. -/
def autorizadaPorSilencio (cal : Calendario) (t : Tramite) (presentacion prorroga dia : Nat)
    (resolucion : Option Nat) : Bool :=
  t == .autorizacionPrevia && !resolucion.any (aTiempoDeDecidir cal presentacion prorroga) &&
    decide (presentacion < dia) && !aTiempoDeDecidir cal presentacion prorroga dia

/-- Sin prórroga, el silencio autoriza el día 61, haya los feriados que haya. -/
theorem silencio_al_dia_61 (cal : Calendario) (p : Nat) :
    autorizadaPorSilencio cal .autorizacionPrevia p 0 (p + 61) none = true ∧
      autorizadaPorSilencio cal .autorizacionPrevia p 0 (p + 60) none = false := by
  constructor
  · simp [autorizadaPorSilencio, aTiempoDeDecidir, enPlazo, enTermino]
  · simp [autorizadaPorSilencio, aTiempoDeDecidir, enPlazo]

/-- Lo que se decide a tiempo sin prórroga también está a tiempo con ella. -/
theorem prorroga_no_acorta (cal : Calendario) {p n d : Nat}
    (h : aTiempoDeDecidir cal p 0 d = true) : aTiempoDeDecidir cal p n d = true := by
  simp only [aTiempoDeDecidir, Bool.or_eq_true] at *
  exact h.imp id (COGEP.enTermino_mono_dias cal (by omega))

/-- Una prórroga nunca adelanta el silencio. -/
theorem prorroga_no_adelanta_el_silencio (cal : Calendario) (t : Tramite) (p n d : Nat)
    (r : Option Nat) (h : autorizadaPorSilencio cal t p n d r = true) :
    autorizadaPorSilencio cal t p 0 d r = true := by
  have sube : ∀ x, aTiempoDeDecidir cal p n x = false → aTiempoDeDecidir cal p 0 x = false := by
    intro x hx
    cases h0 : aTiempoDeDecidir cal p 0 x
    · rfl
    · rw [prorroga_no_acorta cal h0] at hx
      cases hx
  simp only [autorizadaPorSilencio, Bool.and_eq_true, Bool.not_eq_true'] at *
  refine ⟨⟨⟨h.1.1.1, ?_⟩, h.1.2⟩, sube d h.2⟩
  cases r with
  | none => rfl
  | some x => exact sube x h.1.1.2

/-- Si los primeros sesenta días se contaran como hábiles, la autorización tácita nunca llegaría
antes que con la lectura de este módulo. -/
theorem lectura_en_habiles_llega_despues (cal : Calendario) (p d : Nat) (hpd : p < d)
    (h : enTermino cal 60 p d = false) :
    autorizadaPorSilencio cal .autorizacionPrevia p 0 d none = true := by
  have hp : enPlazo 60 p d = false := by
    cases hx : enPlazo 60 p d
    · rfl
    · rw [COGEP.plazo_dentro_de_termino cal hx] at h; cases h
  have hd : p + 60 < d := by
    simp only [enPlazo, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hp
    omega
  simp [autorizadaPorSilencio, aTiempoDeDecidir, hp, enTermino, hpd]
  omega

set_option maxRecDepth 8000 in
/-- Solicitud presentada un lunes (día 0) con la prórroga máxima y sin feriados: el último día para
decidir es el 144, y el silencio autoriza desde el 145. -/
example : aTiempoDeDecidir (semanaHabil []) 0 60 144 = true ∧
    autorizadaPorSilencio (semanaHabil []) .autorizacionPrevia 0 60 145 none = true := by decide

/-- La resolución del día 100 llega tarde y no quita la autorización tácita; la del día 60, o la del mismo
día de la solicitud, sí impide el silencio. -/
example : autorizadaPorSilencio (semanaHabil []) .autorizacionPrevia 0 0 101 (some 100) = true ∧
    autorizadaPorSilencio (semanaHabil []) .autorizacionPrevia 0 0 101 (some 60) = false ∧
    autorizadaPorSilencio (semanaHabil []) .autorizacionPrevia 0 0 101 (some 0) = false := by decide

/-- Lo que resolvió la Superintendencia, según los literales del Art. 21. -/
inductive Decision where
  | autorizar
  | condicionar
  | denegar
  deriving DecidableEq, Repr

/-- Art. 16: "Los actos sólo producirán efectos entre las partes o en relación a terceros una vez
cumplidas las previsiones de los artículos 21 o 23 de la presente Ley, según corresponda." Una
operación condicionada produce efectos cuando se cumple la condición: el literal b) del Art. 21
habla de "Subordinar el acto al cumplimiento de las condiciones". Si ya hubo autorización por silencio
(`porSilencio`, ver `autorizadaPorSilencio`), la negativa o la condición que llega después no se la quita:
vale lo mismo que la expresa (Art. 23). -/
def produceEfectos (t : Tramite) (decision : Option Decision) (condicionesCumplidas
    porSilencio : Bool) : Bool :=
  match t, decision with
  | .autorizacionPrevia, some .autorizar => true
  | .autorizacionPrevia, some .condicionar => porSilencio || condicionesCumplidas
  | .autorizacionPrevia, some .denegar => porSilencio
  | .autorizacionPrevia, none => porSilencio
  | _, _ => true

/-- Art. 23: "La autorización por silencio administrativo producirá en todos los casos los mismos
efectos legales que la autorización expresa". -/
theorem silencio_igual_que_expresa (c s : Bool) :
    produceEfectos .autorizacionPrevia none c true =
      produceEfectos .autorizacionPrevia (some .autorizar) c s := rfl

/-- La negativa a tiempo impide los efectos; la del día 100, sin prórroga, no. -/
example :
    produceEfectos .autorizacionPrevia (some .denegar) false
        (autorizadaPorSilencio (semanaHabil []) .autorizacionPrevia 0 0 101 (some 50)) = false ∧
      produceEfectos .autorizacionPrevia (some .denegar) false
        (autorizadaPorSilencio (semanaHabil []) .autorizacionPrevia 0 0 101 (some 100)) = true := by
  decide

/-! ## Arts. 15, 18 y 24: control y revisión -/

/-- Art. 15: "En caso de que una operación de concentración económica cree, modifique o refuerce el
poder de mercado, la Superintendencia de Competencia Económica podrá denegar la operación de
concentración o determinar medidas o condiciones para que la operación se lleve a cabo." -/
def puedeDenegarOCondicionar (creaPoder modificaPoder refuerzaPoder : Bool) : Bool :=
  creaPoder || modificaPoder || refuerzaPoder

/-- Art. 15: "Habiéndose concretado sin previa notificación, o mientras no se haya expedido la
correspondiente autorización, la Superintendencia podrá ordenar las medidas de desconcentración, o
medidas correctivas o el cese del control". Art. 18: "La falta de notificación y la ejecución no
autorizada" se sancionan; la remisión al "artículo anterior" es al Art. 16 (I-3009). -/
def ejecucionIrregular (t : Tramite) (ejecutada notificada autorizada : Bool) : Bool :=
  t == .autorizacionPrevia && ejecutada && !(notificada && autorizada)

/-- Notificar y ejecutar sin esperar la respuesta es tan irregular como no notificar. -/
theorem notificar_no_basta :
    ejecucionIrregular .autorizacionPrevia true true false =
      ejecucionIrregular .autorizacionPrevia true false false := rfl

/-- Art. 24: las concentraciones autorizadas podrán ser impugnadas en sede administrativa "solamente
cuando dicha resolución se hubiera obtenido en base a información falsa o incompleta proporcionada
por el solicitante". -/
def autorizacionImpugnable (notificadaYAutorizada informacionFalsa informacionIncompleta
    laDioElSolicitante : Bool) : Bool :=
  notificadaYAutorizada && (informacionFalsa || informacionIncompleta) && laDioElSolicitante

end LeyesEcuador.PoderDeMercado
