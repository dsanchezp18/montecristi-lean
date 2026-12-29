import LeyesEcuador.Basico

/-!
# Responsabilidad del empleador por riesgos del trabajo (Código del Trabajo, Arts. 351 a 357, 359, 360, 362, 365, 368, 387 y 405)

Autor: Daniel Sánchez

Quién indemniza (servidores públicos, deudos del personal de salud, empleador
de trabajadores sin seguro), cuándo el empleador queda exento, el seguro
facultativo, el reclamo contra terceros, las cuatro consecuencias del
accidente y cuándo una incapacidad es temporal. Las cuentas de las
indemnizaciones están en `IndemnizacionAccidente.lean` y
`ReglasIndemnizacion.lean`.

Quedan sin regla que se pueda calcular:

* Arts. 347, 348 y 349: definiciones de riesgos del trabajo, accidente de
  trabajo y enfermedades profesionales.
* Art. 350: el derecho a la indemnización es de toda clase de trabajadores; la
  excepción está en el Art. 353, que sí se formaliza.
* Art. 358: los daños no comprendidos quedan sujetos al derecho común.
* Art. 361: la remisión al "cuadro valorativo de disminución de capacidad
  para el trabajo", que no consta en el texto.
* Arts. 363 y 364: el catálogo de enfermedades profesionales y la facultad de la
  Comisión Calificadora de Riesgos de agregar otras.

Defecto del texto vigente: el Art. 361 remite a un cuadro valorativo y el Art.
371 calcula los porcentajes sobre ese cuadro, pero el Código no lo contiene.
Sin cuadro no se puede decidir el mínimo y el máximo del Art. 371; el modelo
los recibe como datos.

Las lecturas que el texto no fija son I-164, I-178, I-179, I-180 e I-3410 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 351: servidores públicos -/

/-- Art. 351: "El Estado, los consejos provinciales, las municipalidades y
demás instituciones de derecho público están obligados a indemnizar a sus
servidores públicos por los riesgos del trabajo inherentes a las funciones
propias del cargo que desempeñan." Y: "Tienen el mismo deber cuando el
accidente fuere consecuencia directa del cumplimiento de comisiones de
servicio, legalmente verificadas y comprobadas." Y: "Se exceptúan de esta
disposición los individuos del Ejército y, en general, los que ejerzan
funciones militares." -/
def entidadPublicaDebeIndemnizar (funcionesMilitares riesgoInherenteAlCargo
    consecuenciaDeComisionVerificada : Bool) : Bool :=
  !funcionesMilitares && (riesgoInherenteAlCargo || consecuenciaDeComisionVerificada)

theorem militar_no_es_indemnizado (r c : Bool) :
    entidadPublicaDebeIndemnizar true r c = false := by
  simp [entidadPublicaDebeIndemnizar]

theorem comision_verificada_indemniza :
    entidadPublicaDebeIndemnizar false false true = true := rfl

/-! ## Art. 352: deudos del personal de salud -/

/-- Art. 352: "Reconócese el derecho que tienen los deudos de los médicos,
especialistas, estudiantes de medicina, enfermeras y empleados en sanidad,
salud pública y en general, de los demás departamentos asistenciales del
Estado, que fallecieren en el ejercicio de sus cargos, por razones de contagio
de enfermedades infectocontagiosas, para reclamar al Estado las
indemnizaciones que corresponden por accidentes de trabajo." -/
def deudosReclamanAlEstado (personalAsistencial fallecioEnElCargo porContagio : Bool) : Bool :=
  personalAsistencial && fallecioEnElCargo && porContagio

theorem sin_contagio_no_hay_reclamo (p f : Bool) :
    deudosReclamanAlEstado p f false = false := by
  simp [deudosReclamanAlEstado]

/-! ## Arts. 353, 354 y 355: indemnización a cargo del empleador -/

/-- Art. 354: las circunstancias que eximen al empleador. -/
structure CircunstanciasDelAccidente where
  /-- Art. 354, numeral 1: "provocado intencionalmente por la víctima o se produjere
  exclusivamente por culpa grave de la misma" -/
  provocadoOCulpaGraveExclusivaDeLaVictima : Bool
  /-- Art. 354, numeral 2: "fuerza mayor extraña al trabajo, entendiéndose por tal la
  que no guarda ninguna relación con el ejercicio de la profesión o trabajo de
  que se trate" -/
  fuerzaMayorExtranaAlTrabajo : Bool
  /-- Art. 355: la imprudencia profesional, "o sea la que es consecuencia de la
  confianza que inspira el ejercicio habitual del trabajo". -/
  imprudenciaProfesional : Bool
  /-- Art. 354, último inciso: "La prueba de las excepciones señaladas en este
  artículo corresponde al empleador." -/
  probadoPorElEmpleador : Bool

/-- Art. 354: "El empleador quedará exento de toda responsabilidad por los
accidentes del trabajo". Solo si alguna de las dos causas está probada por el
empleador (I-180). Art. 355: "no exime al empleador de responsabilidad" la
imprudencia profesional, así que ese campo no cuenta. -/
def empleadorExento (c : CircunstanciasDelAccidente) : Bool :=
  (c.provocadoOCulpaGraveExclusivaDeLaVictima || c.fuerzaMayorExtranaAlTrabajo)
    && c.probadoPorElEmpleador

/-- Art. 355: la imprudencia profesional no cambia si el empleador está
exento. -/
theorem imprudencia_no_exime (c : CircunstanciasDelAccidente) (b : Bool) :
    empleadorExento { c with imprudenciaProfesional := b } = empleadorExento c := rfl

/-- Una causa de exención que el empleador no probó no lo exime. -/
theorem sin_prueba_no_hay_exencion (c : CircunstanciasDelAccidente)
    (h : c.probadoPorElEmpleador = false) : empleadorExento c = false := by
  simp [empleadorExento, h]

/-- Art. 353: "El empleador está obligado a cubrir las indemnizaciones y
prestaciones establecidas en este Título, en todo caso de accidente o
enfermedad profesional, siempre que el trabajador no se hallare comprendido
dentro del régimen del Seguro Social y protegido por éste, salvo los casos
contemplados en el artículo siguiente." Los casos del artículo siguiente son
las exenciones del Art. 354. -/
def empleadorDebeIndemnizar (protegidoPorElSeguroSocial : Bool)
    (c : CircunstanciasDelAccidente) : Bool :=
  !protegidoPorElSeguroSocial && !empleadorExento c

theorem protegido_por_el_iess_no_paga_el_empleador (c : CircunstanciasDelAccidente) :
    empleadorDebeIndemnizar true c = false := by
  simp [empleadorDebeIndemnizar]

/-- Art. 354, numeral 3: exime "respecto de los derechohabientes de la víctima
que hayan provocado voluntariamente el accidente u ocasionándolo por su culpa
grave, únicamente en lo que a esto se refiere". El derechohabiente que lo
provocó pierde su parte; los demás conservan la suya. "La prueba de las excepciones
señaladas en este artículo corresponde al empleador" (I-180). -/
def parteDelDerechohabiente (parte : Centavos) (provocoElAccidente probadoPorElEmpleador : Bool) :
    Centavos :=
  if provocoElAccidente && probadoPorElEmpleador then 0 else parte

theorem quien_provoco_pierde_su_parte (p : Centavos) : parteDelDerechohabiente p true true = 0 := rfl

theorem sin_prueba_conserva_su_parte (p : Centavos) : parteDelDerechohabiente p true false = p := rfl

theorem los_demas_conservan_su_parte (p : Centavos) (b : Bool) :
    parteDelDerechohabiente p false b = p := rfl

/-! ## Art. 356: seguro facultativo -/

/-- Art. 356: "podrá contratar un seguro facultativo a su cargo, constituido a
favor de sus trabajadores, en la propia institución o en una compañía o
cualquier institución similar legalmente establecida, siempre que las
indemnizaciones no sean inferiores a las que prescribe este Código." -/
def seguroFacultativoSuficiente (indemnizacionDelSeguro indemnizacionDelCodigo : Centavos) :
    Bool :=
  decide (indemnizacionDelCodigo ≤ indemnizacionDelSeguro)

/-- Art. 356: "Si no surtiere efecto tal seguro, subsistirá el derecho de los
trabajadores o de sus derechohabientes contra el empleador." Lo que el
empleador sigue debiendo: todo si el seguro no surtió efecto; la diferencia si
surtió efecto y pagó menos que el Código (I-179). -/
def saldoDelEmpleador (indemnizacionDelCodigo pagoDelSeguro : Centavos)
    (surtioEfecto : Bool) : Centavos :=
  if surtioEfecto then indemnizacionDelCodigo - pagoDelSeguro else indemnizacionDelCodigo

/-- Un seguro suficiente que surtió efecto libera al empleador. -/
theorem seguro_suficiente_libera {c s : Centavos} (h : c ≤ s) :
    saldoDelEmpleador c s true = 0 := by
  simp only [saldoDelEmpleador, ite_true]
  exact Nat.sub_eq_zero_of_le h

/-- Si el seguro no surtió efecto, el empleador debe todo. -/
theorem seguro_sin_efecto_no_libera (c s : Centavos) : saldoDelEmpleador c s false = c := rfl

/-! ## Art. 357: responsabilidad de terceros -/

/-- Art. 357: "La indemnización que se reciba de terceros libera al empleador
de su responsabilidad en la parte que el tercero causante del accidente sea
obligado a pagar." Lo que queda a cargo del empleador: solo descuenta lo que se
recibió del tercero, hasta lo que este estaba obligado a pagar. -/
def saldoTrasElTercero (indemnizacion obligacionDelTercero recibido : Centavos) : Centavos :=
  indemnizacion - min recibido obligacionDelTercero

/-- Si el tercero no ha pagado nada, el empleador debe todo. -/
example : saldoTrasElTercero (usd 10000) (usd 10000) 0 = usd 10000 ∧
    saldoTrasElTercero (usd 10000) (usd 10000) (usd 4000) = usd 6000 := by decide

/-- Art. 357: "La acción contra terceros puede ser ejercida por el empleador a
su costa y a nombre de la víctima o al de los que tienen derecho a la
indemnización, si ellos no la hubieren deducido dentro del plazo de treinta
días, contados desde la fecha del accidente." El empleador puede actuar desde
el día 31 (I-164). -/
def empleadorPuedeActuarContraElTercero (diasDesdeElAccidente : Nat)
    (yaReclamaronLosTitulares : Bool) : Bool :=
  decide (30 < diasDesdeElAccidente) && !yaReclamaronLosTitulares

theorem antes_del_dia_31_no_actua (d : Nat) (h : d ≤ 30) (r : Bool) :
    empleadorPuedeActuarContraElTercero d r = false := by
  simp [empleadorPuedeActuarContraElTercero]
  omega

example : empleadorPuedeActuarContraElTercero 31 false = true := by decide
example : empleadorPuedeActuarContraElTercero 31 true = false := by decide

/-! ## Arts. 359 y 362: consecuencias del accidente -/

/-- Art. 359: "Para el efecto del pago de indemnizaciones se distinguen las
siguientes consecuencias del accidente de trabajo". -/
inductive ConsecuenciaDelAccidente where
  /-- Art. 359, numeral 1: "Muerte" -/
  | muerte
  /-- Art. 359, numeral 2: "Incapacidad permanente y absoluta para todo trabajo" -/
  | incapacidadPermanenteYAbsoluta
  /-- Art. 359, numeral 3: "Disminución permanente de la capacidad para el trabajo" -/
  | disminucionPermanente
  /-- Art. 359, numeral 4: "Incapacidad temporal" -/
  | incapacidadTemporal
  deriving DecidableEq, Repr

/-- Las cuatro consecuencias del Art. 359 son distintas y no hay otras. -/
theorem consecuencias_son_cuatro (c : ConsecuenciaDelAccidente) :
    c = .muerte ∨ c = .incapacidadPermanenteYAbsoluta ∨ c = .disminucionPermanente
      ∨ c = .incapacidadTemporal := by
  cases c <;> simp

/-- Art. 362: "Ocasiona incapacidad temporal toda lesión curada dentro del
plazo de un año de producida y que deja al trabajador capacitado para su
trabajo habitual." Un año tiene 365 días (I-178). -/
def esIncapacidadTemporal (diasHastaLaCuracion : Nat) (capacitadoParaSuTrabajoHabitual : Bool) :
    Bool :=
  decide (diasHastaLaCuracion ≤ 365) && capacitadoParaSuTrabajoHabitual

example : esIncapacidadTemporal 365 true = true := by decide
example : esIncapacidadTemporal 366 true = false := by decide
example : esIncapacidadTemporal 30 false = false := by decide

/-! ## Art. 360: incapacidad permanente y absoluta -/

/-- Las lesiones del Art. 360. La visión va en porcentajes: la agudeza del ojo que queda y la disminución de cada ojo, ambas después de corrección por lentes. -/
structure Lesiones where
  /-- Numeral 1, la pérdida de extremidades o de sus partes esenciales. -/
  perdidaDeExtremidades : Bool
  /-- Numeral 2, la pérdida de movimiento equivalente. -/
  perdidaDeMovimiento : Bool
  cegueraDeAmbosOjos : Bool
  perdioUnOjo : Bool
  agudezaDelOtroOjo : Nat
  disminucionOjoIzquierdo : Nat
  disminucionOjoDerecho : Nat
  enajenacionMentalIncurable : Bool
  /-- Numeral 7, lesiones incurables que impiden todo trabajo. -/
  lesionOrganicaIncurableQueImpideTodoTrabajo : Bool
  /-- Numeral 8, epilepsia traumática que impide todo trabajo. -/
  epilepsiaQueImpideTodoTrabajo : Bool

/-- Art. 360, numeral 4: "La pérdida de un ojo, siempre que el otro no tenga acuidad visual mayor del cincuenta por ciento después de corrección por lentes". -/
def perdidaDeUnOjoIncapacita (l : Lesiones) : Bool :=
  l.perdioUnOjo && decide (l.agudezaDelOtroOjo ≤ 50)

/-- Art. 360, numeral 5: "La disminución de la visión en un setenta y cinco por ciento de lo normal en ambos ojos, después de corrección por lentes". La cifra se lee como un mínimo en cada ojo (I-3410). -/
def disminucionDeAmbosOjosIncapacita (l : Lesiones) : Bool :=
  decide (75 ≤ l.disminucionOjoIzquierdo) && decide (75 ≤ l.disminucionOjoDerecho)

/-- Art. 360: "Producen incapacidad permanente y absoluta para todo trabajo las lesiones siguientes:" -/
def incapacidadPermanenteYAbsoluta (l : Lesiones) : Bool :=
  l.perdidaDeExtremidades || l.perdidaDeMovimiento || l.cegueraDeAmbosOjos
    || perdidaDeUnOjoIncapacita l || disminucionDeAmbosOjosIncapacita l
    || l.enajenacionMentalIncurable || l.lesionOrganicaIncurableQueImpideTodoTrabajo
    || l.epilepsiaQueImpideTodoTrabajo

/-- Ninguna de las lesiones del Art. 360. -/
def sinLesiones : Lesiones :=
  { perdidaDeExtremidades := false, perdidaDeMovimiento := false, cegueraDeAmbosOjos := false
    perdioUnOjo := false, agudezaDelOtroOjo := 100, disminucionOjoIzquierdo := 0
    disminucionOjoDerecho := 0, enajenacionMentalIncurable := false
    lesionOrganicaIncurableQueImpideTodoTrabajo := false
    epilepsiaQueImpideTodoTrabajo := false }

/-- Art. 360, numeral 4: con la mitad de la visión en el otro ojo hay incapacidad absoluta; con un punto más, no. -/
example :
    incapacidadPermanenteYAbsoluta { sinLesiones with perdioUnOjo := true, agudezaDelOtroOjo := 50 } = true ∧
      incapacidadPermanenteYAbsoluta { sinLesiones with perdioUnOjo := true, agudezaDelOtroOjo := 51 } = false := by
  decide

/-- Art. 360, numeral 5: la disminución de un solo ojo no basta. -/
example :
    incapacidadPermanenteYAbsoluta { sinLesiones with disminucionOjoIzquierdo := 100 } = false := by
  decide

/-! ## Art. 365: asistencia en caso de accidente -/

/-- Art. 365: el empleador presta asistencia al trabajador "hasta que, según el dictamen médico, esté en condiciones de volver al trabajo o se le declare comprendido en alguno de los casos de incapacidad permanente y no requiera ya de asistencia médica." -/
def debeAsistencia (puedeVolver declaradoIncapazPermanente requiereAsistencia : Bool) : Bool :=
  !puedeVolver && !(declaradoIncapazPermanente && !requiereAsistencia)

/-- Art. 365: la declaración de incapacidad permanente no termina la asistencia mientras se la necesite. -/
theorem incapaz_que_requiere_sigue_asistido : debeAsistencia false true true = true := rfl

/-! ## Arts. 368, 387 y 405: trayecto, denuncia e informes -/

/-- Art. 368: para quien no está afiliado, el accidente se considera ocurrido en el lugar de trabajo "desde el momento en que el trabajador sale de su domicilio con dirección a su lugar de trabajo y viceversa, esto último según reglamentación." -/
def cuentaComoLugarDeTrabajo (enElLugarDeTrabajo enElTrayecto : Bool) : Bool :=
  enElLugarDeTrabajo || enElTrayecto

/-- Lo que el Art. 387 pide a la denuncia. -/
structure DenunciaDeAccidente where
  causasYCircunstancias : Bool
  victimasYLugar : Bool
  naturalezaDeLasLesiones : Bool
  personasConDerecho : Bool
  remuneracionDeLaVictima : Bool
  empleadorYDomicilio : Bool

/-- Art. 387: "En la denuncia se hará constar:" -/
def denunciaCompleta (d : DenunciaDeAccidente) : Bool :=
  d.causasYCircunstancias && d.victimasYLugar && d.naturalezaDeLasLesiones
    && d.personasConDerecho && d.remuneracionDeLaVictima && d.empleadorYDomicilio

/-- Art. 405: "En caso de muerte bastará el informe del médico que atendió al paciente, informe que podrá ser revisado por la Comisión Calificadora si el juez lo creyere necesario." -/
def informeSuficiente (muerte informeDelMedicoTratante informeDeLaComision : Bool) : Bool :=
  informeDeLaComision || (muerte && informeDelMedicoTratante)

/-- Art. 405: sin muerte, el informe del médico tratante no basta. -/
theorem sin_muerte_decide_la_comision (m : Bool) : informeSuficiente false m false = false := by
  simp [informeSuficiente]

end LeyesEcuador.CodigoTrabajo
