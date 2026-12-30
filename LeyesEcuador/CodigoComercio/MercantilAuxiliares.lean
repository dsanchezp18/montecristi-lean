import LeyesEcuador.Basico

/-!
# Mandatarios, dependientes y contratos inteligentes (Código de Comercio, Arts. 51 a 57, 62 a 65, 67 a 73 y 77)

Autor: Daniel Sánchez

Cuándo el acto de un apoderado, de un dependiente o de un programa obliga al comerciante, y qué
pasa cuando se excede. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-! ## Arts. 51 a 57: el mandato mercantil -/

/-- Art. 51: el mandato "se otorgará por escritura pública y deberá inscribirse en el" Libro de
Sujetos Mercantiles. -/
def mandatoEnForma (escrituraPublica inscrito : Bool) : Bool := escrituraPublica && inscrito

example : mandatoEnForma true false = false := by decide

/-- Art. 52: el acto de quien en el establecimiento se comporta como apoderado, o fue dado a
conocer como autorizado, "se reputa acto del comerciante o empresario, a menos que se demuestre que
el destinatario de la declaración actuó con conocimiento de la falta de representación." -/
def actoAparenteObligaAlComerciante (enElEstablecimiento apariencia dadoAConocer
    terceroSabiaQueNoRepresenta : Bool) : Bool :=
  enElEstablecimiento && (apariencia || dadoAConocer) && !terceroSabiaQueNoRepresenta

example : actoAparenteObligaAlComerciante true true false false = true := by decide
example : actoAparenteObligaAlComerciante true true false true = false := by decide

/-- Art. 53: el negocio en manifiesta contraposición con los intereses del representado, que el
tercero pueda o deba percibir, "dará derecho al representado para que solicite la rescisión del
acto o negocio y el representante será responsable de los perjuicios". -/
def rescindiblePorConflicto (contraposicionManifiesta terceroPudoPercibirla : Bool) : Bool :=
  contraposicionManifiesta && terceroPudoPercibirla

/-- Art. 54: "No podrá el representante del comerciante o empresario contratar consigo mismo, ya
sea que actúe en su propio nombre o como representante de un tercero, salvo expresa autorización
del representado." El acto en contra es rescindible. -/
def rescindiblePorAutocontrato (consigoMismo autorizacionExpresa : Bool) : Bool :=
  consigoMismo && !autorizacionExpresa

example : rescindiblePorConflicto true false = false := by decide
example : rescindiblePorAutocontrato true false = true := by decide
example : rescindiblePorAutocontrato true true = false := by decide

/-- Art. 55: el apoderado general ejecuta los actos del giro ordinario, pero "necesitará un poder
especial para aquellos respecto de los cuales la ley así lo exija, y en particular para gravar o
enajenar activos". -/
def apoderadoGeneralPuede (delGiro gravaOEnajenaActivos leyExigeEspecial tienePoderEspecial : Bool) :
    Bool :=
  if gravaOEnajenaActivos || leyExigeEspecial then tienePoderEspecial else delGiro

example : apoderadoGeneralPuede true true false false = false := by decide
example : apoderadoGeneralPuede true false false false = true := by decide

/-- Art. 55: "Las limitaciones de las facultades del apoderado general no serán oponibles a
terceros de buena fe aunque se hubieran inscrito en el Registro Mercantil." -/
def limitacionOponible (terceroDeBuenaFe _inscrita : Bool) : Bool := !terceroDeBuenaFe

theorem la_inscripcion_no_cambia_nada (b i j : Bool) :
    limitacionOponible b i = limitacionOponible b j := rfl

/-- A quién demanda el tercero. -/
inductive Obligado where
  | elEmpresario
  | quienActuo
  deriving Repr, DecidableEq

/-- Art. 56: el apoderado general que actúa dentro del poder obliga al comerciante, y los terceros
"sólo tendrán acción contra el empresario." Si es notoriamente de la empresa y el acto es del giro,
obliga al empresario "aun cuando aquel no lo haya expresado al tiempo de realizarlos." Este caso no
pide que esté dentro del poder. -/
def obligadoPorElApoderadoGeneral (dentroDelPoder actuaEnNombreAjeno notorioYDelGiro : Bool) :
    Obligado :=
  if (dentroDelPoder && actuaEnNombreAjeno) || notorioYDelGiro then .elEmpresario else .quienActuo

example : obligadoPorElApoderadoGeneral true false true = .elEmpresario := by decide

/-- Art. 57: la modificación y la revocación del poder general se anotan en el Registro; en su
defecto "serán inoponibles a terceros, salvo que se pruebe que estos conocían la modificación o la
revocación en el momento de perfeccionarse el negocio." -/
def revocacionOponible (anotada terceroLaConocia : Bool) : Bool := anotada || terceroLaConocia

example : revocacionOponible false false = false := by decide

/-! ## Arts. 62 a 73: los dependientes -/

/-- Art. 62: la relación se rige por el Código del Trabajo, pero "los dependientes tienen derecho a
la indemnización de las pérdidas y gastos extraordinarios que hicieren por consecuencia inmediata
del servicio que prestaren." -/
def seIndemnizaAlDependiente (extraordinario consecuenciaInmediata : Bool) : Bool :=
  extraordinario && consecuenciaInmediata

example : seIndemnizaAlDependiente true false = false := by decide

/-- Art. 63: quien aparezca públicamente desempeñando una función que implique trato con terceros
obliga al comerciante "mientras no intervenga reclamación del principal." -/
def aparienciaObligaAlPrincipal (apareceEnLaFuncion reclamaElPrincipal : Bool) : Bool :=
  apareceEnLaFuncion && !reclamaElPrincipal

example : aparienciaObligaAlPrincipal true true = false := by decide

/-- Actos para los que el dependiente necesita escritura. -/
inductive ActoDelDependiente where
  | operacionDelTrafico
  | firmarCorrespondencia
  | suscribirPagares
  | girarAceptarOEndosarLetras
  | suscribirObligaciones
  | constituirCauciones
  | viajar
  deriving Repr, DecidableEq

/-- Art. 64: la autorización para firmar la correspondencia, suscribir pagarés, girar letras,
constituir cauciones y la del dependiente viajero "deben otorgarse por escritura pública." -/
def autorizacionExigeEscritura : ActoDelDependiente → Bool
  | .operacionDelTrafico => false
  | _ => true

/-- Art. 67: la violación de las instrucciones o el abuso de confianza del dependiente "no exoneran
a sus principales de la obligación de llevar a ejecución los contratos celebrados." -/
def principalCumple (contratoLoObliga _violoInstrucciones : Bool) : Bool := contratoLoObliga

/-- Art. 64: los contratos que celebre el dependiente con quienes el principal lo dio a conocer como
autorizado "obligan al principal." Art. 63: también obligan los que por sus labores alternan con
terceros "cuando ejecutan las operaciones concernientes al giro". -/
def dependienteObliga (acto : ActoDelDependiente)
    (dadoAConocer alternaConTercerosYEsDelGiro conEscritura violo : Bool) : Bool :=
  principalCumple
    (if autorizacionExigeEscritura acto then conEscritura
      else dadoAConocer || alternaConTercerosYEsDelGiro) violo

theorem sin_escritura_no_gira_letras (d t v : Bool) :
    dependienteObliga .girarAceptarOEndosarLetras d t false v = false := rfl

theorem el_abuso_no_exonera (a : ActoDelDependiente) (d t e : Bool) :
    dependienteObliga a d t e true = dependienteObliga a d t e false := rfl

/-- Art. 65: los dependientes que venden al por menor pueden cobrar; los que venden al por mayor,
"siempre que las ventas se hagan al contado y que el pago se verifique en el mismo almacén en que
sirvan." La exigencia de autorización para el crédito y el pago fuera del almacén se lee solo para
las ventas al por mayor (I-4615). -/
def dependientePuedeCobrar (porMayor alContado enElAlmacen autorizadoACobrar : Bool) : Bool :=
  autorizadoACobrar || !porMayor || (alContado && enElAlmacen)

example : dependientePuedeCobrar false false false false = true := by decide
example : dependientePuedeCobrar true false true false = false := by decide
example : dependientePuedeCobrar true true true false = true := by decide

/-- Art. 68: se presume que el dependiente contrató por cuenta del principal si el contrato es del
giro ordinario, fue por orden del principal, este lo ratificó, el resultado le aprovecha o el acto
se ejecutó en el establecimiento. -/
structure ContratoDeDependiente where
  expresaQueObraPorPoder : Bool
  delGiroOrdinario : Bool
  porOrdenDelPrincipal : Bool
  ratificado : Bool
  provechoDelPrincipal : Bool
  enElEstablecimiento : Bool
  deriving Repr, DecidableEq

def presumeCuentaDelPrincipal (c : ContratoDeDependiente) : Bool :=
  c.delGiroOrdinario || c.porOrdenDelPrincipal || c.ratificado || c.provechoDelPrincipal ||
    c.enElEstablecimiento

/-- Art. 68: el dependiente que no expresa que obra por poder, o del que no se puede presumir que
obra por cuenta de un principal, queda obligado personalmente. La «o» del texto se lee como «y»:
la presunción basta (I-4005). -/
def dependienteQuedaObligado (c : ContratoDeDependiente) : Bool :=
  !c.expresaQueObraPorPoder && !presumeCuentaDelPrincipal c

example : dependienteQuedaObligado ⟨false, false, false, false, false, false⟩ = true := by decide
example : dependienteQuedaObligado ⟨false, true, false, false, false, false⟩ = false := by decide

/-- Art. 69: el dependiente no delega sus funciones sin noticia o consentimiento del principal; aun
así, "Si el resultado de la negociación se convierte en provecho del principal, o el acto fuera
realizado dentro de su establecimiento comercial, este quedará obligado frente al tercero." -/
def principalObligadoPorDelegado (consintio provecho enElEstablecimiento : Bool) : Bool :=
  consintio || provecho || enElEstablecimiento

example : principalObligadoPorDelegado false false false = false := by decide

/-- Art. 70: se prohíbe al dependiente traficar por su cuenta en el mismo género sin autorización;
"En caso de contravención se aplicarán al principal las utilidades que produzcan las
negociaciones, quedando las pérdidas por cuenta de aquellos." Devuelve lo que pasa al principal. -/
def paraElPrincipal (autorizado : Bool) (utilidad _perdida : Centavos) : Centavos :=
  if autorizado then 0 else utilidad

theorem las_perdidas_no_pasan (a : Bool) (u p q : Centavos) :
    paraElPrincipal a u p = paraElPrincipal a u q := rfl

/-- Art. 71: el principal no opone a terceros de buena fe la revocación del poder especial, por
operaciones posteriores, "a menos que se revoque en la misma forma en que se otorgó la autorización
y se la haga conocer en debida forma." -/
def revocacionEspecialOponible (terceroDeBuenaFe mismaForma dadaAConocer : Bool) : Bool :=
  !terceroDeBuenaFe || (mismaForma && dadaAConocer)

example : revocacionEspecialOponible true true false = false := by decide

/-- Art. 72: además de los modos del Código Civil, el mandato del dependiente se extingue "Por su
absoluta inhabilitación para el servicio estipulado", por la enajenación del establecimiento o por
haber perdido su condición. -/
def mandatoDelDependienteSeExtingue (modoCivil inhabilitacionAbsoluta establecimientoEnajenado
    perdioLaCondicion : Bool) : Bool :=
  modoCivil || inhabilitacionAbsoluta || establecimientoEnajenado || perdioLaCondicion

example : mandatoDelDependienteSeExtingue false false true false = true := by decide

/-- Art. 73: las multas del dependiente en su empleo "se harán efectivas sobre los bienes de la
empresa, sin perjuicio del derecho del principal a repetir contra el dependiente por los perjuicios
causados". Devuelve lo que paga la empresa y lo que puede repetir. -/
def multaDelDependiente (multa : Centavos) : Centavos × Centavos := (multa, multa)

theorem la_empresa_paga_la_multa (m : Centavos) : (multaDelDependiente m).1 = m := rfl

/-! ## Art. 77: los contratos inteligentes -/

/-- Quién responde de las obligaciones de un contrato inteligente. -/
inductive ResponsableDelContratoInteligente where
  | segunLoEstipulado
  | quienesAdministranOControlanElPrograma
  deriving Repr, DecidableEq

/-- Art. 77: "A falta de estipulación contractual, los administradores de dicho programa o quienes
tengan su control, serán responsables por las obligaciones contractuales y extracontractuales que
se desprendan de los contratos celebrados de esta forma". -/
def responsableDelContratoInteligente (hayEstipulacion : Bool) : ResponsableDelContratoInteligente :=
  if hayEstipulacion then .segunLoEstipulado else .quienesAdministranOControlanElPrograma

example : responsableDelContratoInteligente false = .quienesAdministranOControlanElPrograma := rfl

end LeyesEcuador.CodigoComercio
