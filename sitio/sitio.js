// Cada bloque corre solo en la página que tiene su contenedor.
const datos = JSON.parse(document.getElementById("datos").textContent);
const $ = selector => document.querySelector(selector);
const escapar = texto => String(texto).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
const lean = enunciado => escapar(enunciado).replace(/^theorem\b/, '<span class="k">theorem</span>');
const numero = n => n.toLocaleString("es-EC");
const fechaCorta = d => d.toLocaleString("es-EC", { day: "numeric", month: "short", hour: "2-digit", minute: "2-digit" });

// Cómo funciona: el código de la regla del voto y la calculadora.
if ($("#codigo-voto")) {
  $("#codigo-voto").innerHTML = lean(datos.extractos.voto_obligatorio_edad.split(":= by")[0].trim());
  function votoArt62() {
    const edad = Number($("#p-edad").value);
    const caso = {
      edad,
      goce: $("#p-goce").checked,
      exterior: $("#p-exterior").checked,
      fuerza: $("#p-fuerza").checked,
      discapacidad: $("#p-discapacidad").checked,
    };
    $("#p-edad-valor").textContent = edad;
    let veredicto, razon;
    if (!caso.goce || edad < 16) {
      veredicto = "Sin derecho al voto";
      razon = !caso.goce ? "No está en goce de sus derechos políticos." : "Es menor de 16 años.";
    } else if (edad < 18 || edad >= 65 || caso.exterior || caso.fuerza || caso.discapacidad) {
      veredicto = "Voto facultativo";
      razon = "Numeral 2: " + [
        edad < 18 ? "tiene entre 16 y 17 años" : null,
        edad >= 65 ? "tiene 65 años o más" : null,
        caso.exterior ? "vive en el exterior" : null,
        caso.fuerza ? "integra las Fuerzas Armadas o la Policía" : null,
        caso.discapacidad ? "tiene una discapacidad" : null,
      ].filter(Boolean).join(", ") + ".";
    } else {
      veredicto = "Voto obligatorio";
      razon = "Numeral 1: tiene 18 años cumplidos o más y no cae en ningún caso del numeral 2.";
    }
    $("#p-veredicto").textContent = veredicto;
    $("#p-razon").textContent = razon;
    const campos = [`edad := ${edad}`];
    if (!caso.goce) campos.push("enGoceDerechosPoliticos := false");
    if (caso.exterior) campos.push("resideExterior := true");
    if (caso.fuerza) campos.push("fuerzaPublica := true");
    if (caso.discapacidad) campos.push("discapacidad := true");
    const valor = { "Sin derecho al voto": ".sinDerecho", "Voto facultativo": ".facultativo", "Voto obligatorio": ".obligatorio" }[veredicto];
    $("#p-lean").textContent = `voto { ${campos.join(", ")} } = ${valor}`;
    const aviso = $("#p-aviso");
    aviso.hidden = !(edad === 18 || edad === 65) || !caso.goce;
    aviso.textContent = edad === 18
      ? "Aquí está la ambigüedad: el numeral 1 habla de \"mayores de dieciocho\" y el 2 de quienes tienen \"entre dieciséis y dieciocho\". Una persona de 18 cabe en los dos. El modelo lee \"mayor de 18\" como \"ha cumplido 18\" (I-04)."
      : "El texto dice \"mayores de sesenta y cinco años\". El modelo lee que el voto es facultativo desde que la persona cumple 65 (I-04).";
  }
  ["p-edad", "p-goce", "p-exterior", "p-fuerza", "p-discapacidad"].forEach(id => $("#" + id).addEventListener("input", votoArt62));
  votoArt62();
}

// Gráficos de avance: una línea escalonada por commit, con globo al pasar el cursor.
if ($("#grafico-articulos")) {
  function grafico(contenedor, puntos) {
    const ancho = 560, alto = 220, m = { arriba: 12, derecha: 44, abajo: 26, izquierda: 40 };
    const t0 = puntos[0].t, t1 = puntos[puntos.length - 1].t;
    const vmax = Math.max(...puntos.map(p => p.v));
    const paso = [1, 2, 5, 10, 20, 25, 50, 100, 200, 250, 500].find(s => vmax / s <= 5) || 1000;
    const techo = Math.ceil(vmax / paso) * paso;
    const x = t => m.izquierda + (t - t0) / (t1 - t0 || 1) * (ancho - m.izquierda - m.derecha);
    const y = v => alto - m.abajo - v / techo * (alto - m.arriba - m.abajo);

    let ruta = `M${x(puntos[0].t)},${y(puntos[0].v)}`;
    puntos.slice(1).forEach(p => { ruta += `H${x(p.t)}V${y(p.v)}`; });
    const area = `${ruta}V${y(0)}H${x(puntos[0].t)}Z`;

    const rejilla = [];
    for (let v = 0; v <= techo; v += paso) {
      rejilla.push(`<line x1="${m.izquierda}" x2="${ancho - m.derecha}" y1="${y(v)}" y2="${y(v)}"/>`);
      rejilla.push(`<text x="${m.izquierda - 8}" y="${y(v) + 4}" text-anchor="end">${numero(v)}</text>`);
    }
    const horas = [1, 3, 6, 12, 24, 72, 168, 720].find(h => (t1 - t0) / (h * 3600e3) <= 5) || 2160;
    const marcas = [];
    for (let t = Math.ceil(t0 / (horas * 3600e3)) * horas * 3600e3; t <= t1; t += horas * 3600e3) {
      const d = new Date(t);
      const etiqueta = horas >= 24
        ? d.toLocaleDateString("es-EC", { day: "numeric", month: "short" })
        : d.toLocaleString("es-EC", { day: "numeric", month: "short", hour: "2-digit" });
      marcas.push(`<text x="${x(t)}" y="${alto - 6}" text-anchor="middle">${etiqueta}</text>`);
    }
    const ultimo = puntos[puntos.length - 1];
    contenedor.insertAdjacentHTML("beforeend", `
      <svg viewBox="0 0 ${ancho} ${alto}" role="img" aria-label="${escapar(contenedor.querySelector("h3").textContent)}">
        <g class="rejilla eje">${rejilla.join("")}</g>
        <g class="eje">${marcas.join("")}</g>
        <path class="area" d="${area}"/>
        <path class="linea" d="${ruta}"/>
        <circle class="punto" cx="${x(ultimo.t)}" cy="${y(ultimo.v)}" r="4.5"/>
        <text class="valor-final" x="${x(ultimo.t) + 8}" y="${y(ultimo.v) + 4}">${numero(ultimo.v)}</text>
        <line class="cruz" y1="${m.arriba}" y2="${alto - m.abajo}" visibility="hidden"/>
        <circle class="punto cursor" r="5" visibility="hidden"/>
        <rect x="${m.izquierda}" y="0" width="${ancho - m.izquierda - m.derecha}" height="${alto}" fill="transparent"/>
      </svg>
      <div class="globo"></div>`);
    const svg = contenedor.querySelector("svg"), globo = contenedor.querySelector(".globo");
    const cruz = svg.querySelector(".cruz"), cursor = svg.querySelector(".cursor");
    svg.addEventListener("pointermove", evento => {
      const caja = svg.getBoundingClientRect();
      const tx = t0 + ((evento.clientX - caja.left) / caja.width * ancho - m.izquierda) / (ancho - m.izquierda - m.derecha) * (t1 - t0);
      const p = puntos.reduce((mejor, q) => Math.abs(q.t - tx) < Math.abs(mejor.t - tx) ? q : mejor);
      cruz.setAttribute("x1", x(p.t)); cruz.setAttribute("x2", x(p.t)); cruz.setAttribute("visibility", "visible");
      cursor.setAttribute("cx", x(p.t)); cursor.setAttribute("cy", y(p.v)); cursor.setAttribute("visibility", "visible");
      globo.innerHTML = `<b>${numero(p.v)}</b> · ${fechaCorta(new Date(p.t))}<br>${escapar(p.mensaje)}`;
      const izquierda = x(p.t) / ancho * caja.width + 18;
      globo.style.left = Math.min(izquierda, caja.width - 290) + "px";
      globo.style.top = (y(p.v) / alto * caja.height + 30) + "px";
      globo.style.opacity = 1;
    });
    svg.addEventListener("pointerleave", () => {
      globo.style.opacity = 0; cruz.setAttribute("visibility", "hidden"); cursor.setAttribute("visibility", "hidden");
    });
  }

  const historial = datos.historial.map(c => ({ ...c, t: Date.parse(c.fecha) }));
  grafico($("#grafico-articulos"), historial
    .filter(c => c.formalizados.constitucion !== null && c.formalizados.constitucion !== undefined)
    .map(c => ({ t: c.t, v: c.formalizados.constitucion, mensaje: c.mensaje })));
  grafico($("#grafico-teoremas"), historial.map(c => ({ t: c.t, v: c.teoremas, mensaje: c.mensaje })));
  $("#commits").innerHTML = historial.slice().reverse().map(c => `
    <li><span class="fecha">${fechaCorta(new Date(c.t))}</span>
    <a class="mono" href="${datos.repo}/commit/${c.commit}">${c.commit}</a>
    <span>${escapar(c.mensaje)}</span></li>`).join("");
}

// Hallazgos: tarjetas con su cita y, si tiene, el enunciado del teorema leído del código.
if ($("#abiertos")) {
  function tarjeta(h) {
    const citas = (h.citas || []).map(c => `<blockquote>"${escapar(c)}"</blockquote>`).join("");
    const textos = h.texto.map(t => `<p>${escapar(t)}</p>`).join("");
    const codigo = h.enunciado ? `<pre>${lean(h.enunciado)}</pre>` : "";
    const ley = datos.normas.find(n => n.clave === h.norma);
    const estado = h.estado ? `<p class="estado">${escapar(h.estado)}</p>` : "";
    const fuente = h.fuente ? `<p><a href="${escapar(h.fuente.url)}">${escapar(h.fuente.texto)}</a></p>` : "";
    return `<div class="tarjeta"><div class="art">${ley ? escapar(ley.corto) + ", " : ""}${escapar(h.articulos)}</div><h3>${escapar(h.titulo)}</h3>${estado}${citas}${textos}${codigo}${fuente}</div>`;
  }
  $("#abiertos").innerHTML = datos.hallazgos.filter(h => h.tipo === "abierto").map(tarjeta).join("");
  $("#teoremas").innerHTML = datos.hallazgos.filter(h => h.tipo === "teorema").map(tarjeta).join("");
}

// Normas: una pestaña por norma, con su mapa de artículos (si tiene ledger) y sus módulos.
if ($("#pestanas")) {
  function panelNorma(norma) {
    const r = norma.resumen;
    const articulos = datos.articulos[norma.clave] || [];
    const modulos = datos.modulos.filter(mod => mod.norma === norma.clave);
    const mini = [
      articulos.length ? [`${numero(r.formalizados)} de ${numero(articulos.length)}`, "artículos formalizados"] : null,
      [numero(r.modulos), r.modulos === 1 ? "módulo" : "módulos"],
      [numero(r.teoremas), "teoremas"],
      [numero(r.definiciones), "definiciones"],
      [numero(r.ejemplos), "ejemplos comprobados"],
      r.citas ? [numero(r.citas), "citas verificadas"] : null,
      r.interpretaciones ? [numero(r.interpretaciones), "interpretaciones"] : null,
    ].filter(Boolean).map(([b, s]) => `<div><b>${b}</b><span>${s}</span></div>`).join("");
    const mapa = articulos.length ? `
      <h3 class="subtitulo">Los ${numero(articulos.length)} artículos</h3>
      <p class="intro">Cada cuadro representa un artículo en el orden de la norma. Puedes elegirlo en el mapa o buscarlo en la lista.</p>
      <div class="leyenda">
        <span><i style="background: var(--serie)"></i>Formalizado (${numero(r.formalizados)})</span>
        <span><i style="background: var(--celda)"></i>Sin regla calculable (${numero(r.sin_regla)})</span>
        ${r.derogados ? `<span><i class="derogado"></i>Derogado (${numero(r.derogados)})</span>` : ""}
        ${r.pendientes ? `<span><i class="pendiente"></i>Pendiente (${numero(r.pendientes)})</span>` : ""}
      </div>
      ${norma.citas_por_articulo ? "" : '<p class="nota">El informe de citas agrupa algunos artículos. Solo se muestra el total de la norma.</p>'}
      <label class="selector-articulo">Ir al artículo
        <select><option value="" disabled selected>Elige un artículo</option></select>
      </label>
      <div class="ficha" aria-live="polite"><p>Elige un artículo para ver su estado, su nota y sus módulos.</p></div>
      <div class="mapa" data-norma="${norma.clave}"></div>` : "";
    const listaModulos = modulos.map((mod, i) => `
      <details data-modulo="${i}">
        <summary><span><span class="nombre">${escapar(mod.titulo)}</span><br><span class="archivo mono">${escapar(mod.ruta)}</span></span>
        <span class="conteo">${mod.teoremas.length} teoremas · ${mod.definiciones} definiciones · ${mod.ejemplos} ejemplos</span></summary>
        <div class="teoremas"></div>
      </details>`).join("");
    return `<div class="panel-norma" role="tabpanel" id="panel-${norma.clave}" hidden>
      <p class="detalle-norma">${escapar(norma.nombre)}. ${escapar(norma.detalle)}.</p>
      <div class="mini">${mini}</div>
      ${mapa}
      <h3 class="subtitulo">Módulos</h3>
      <div class="modulos">${listaModulos}</div>
      ${referencias(norma.clave)}
    </div>`;
  }

  // Referencias: cada tabla del chequeo de remisiones, tal como sale del script.
  const etiquetas = {
    texto: "Texto", parte: "Parte", articulo: "Artículo", tipo: "Tipo", referencia: "Referencia",
    estado_ley: "Estado de la ley", origen: "Artículo", destino: "Remite al", contexto: "Contexto",
    chequeo: "Chequeo", detalle: "Detalle", derogada_por: "Derogada por", en_2005: "En 2005",
    en_2026: "En 2026", reformas_del_articulo: "Reformas del artículo",
  };
  function referencias(clave) {
    const tablas = datos.referencias[clave] || [];
    if (!tablas.length) return "";
    return `<h3 class="subtitulo">Referencias verificadas</h3>` + tablas.map(t => {
      const columnas = Object.keys(t.filas[0] || {});
      const tabla = `<div class="tabla"><table><thead><tr>${columnas.map(c => `<th>${escapar(etiquetas[c] || c)}</th>`).join("")}</tr></thead>
        <tbody>${t.filas.map(f => `<tr>${columnas.map(c => `<td>${escapar(f[c] || "")}</td>`).join("")}</tr>`).join("")}</tbody></table></div>`;
      const cuerpo = t.filas.length > 12
        ? `<details class="historial"><summary>Ver las ${numero(t.filas.length)} filas</summary><div style="max-height: 420px; overflow: auto; padding: 0 12px 12px">${tabla}</div></details>`
        : tabla;
      return `<p><b>${escapar(t.titulo)}.</b> ${escapar(t.nota)}</p>${cuerpo}`;
    }).join("");
  }

  $("#pestanas").innerHTML = datos.normas.map((n, i) =>
    `<button role="tab" aria-selected="${i === 0}" aria-controls="panel-${n.clave}" data-clave="${n.clave}">${escapar(n.corto)}</button>`).join("");
  $("#paneles").innerHTML = datos.normas.map(panelNorma).join("");
  function abrir(clave) {
    document.querySelectorAll("#pestanas button").forEach(b => b.setAttribute("aria-selected", b.dataset.clave === clave));
    document.querySelectorAll(".panel-norma").forEach(p => { p.hidden = p.id !== `panel-${clave}`; });
  }
  $("#pestanas").addEventListener("click", e => { if (e.target.dataset.clave) location.hash = e.target.dataset.clave; });
  // normas.html#coip abre esa norma.
  const abrirDesdeEnlace = () => {
    const clave = location.hash.slice(1);
    abrir(datos.normas.some(n => n.clave === clave) ? clave : datos.normas[0].clave);
  };
  addEventListener("hashchange", abrirDesdeEnlace);
  abrirDesdeEnlace();

  const estados = { formalizado: "Formalizado", sin_regla: "Sin regla calculable", derogado: "Derogado", pendiente: "Pendiente" };
  function nombreArticulo(id) {
    const sinNumero = /^innumerado-tras-([\d.]+)-(\d+)$/.exec(id);
    return sinNumero ? `Innumerado ${sinNumero[2]} tras el art. ${sinNumero[1]}` : `Art. ${id}`;
  }
  document.querySelectorAll(".mapa").forEach(mapa => {
    const clave = mapa.dataset.norma;
    const norma = datos.normas.find(n => n.clave === clave);
    const selector = mapa.parentElement.querySelector(".selector-articulo select");
    const ficha = mapa.parentElement.querySelector(".ficha");
    const modulo = datos.repo + "/blob/main/LeyesEcuador/" + norma.carpeta + "/";
    const botones = new Map();
    selector.addEventListener("change", () => botones.get(selector.value).click());
    datos.articulos[clave].forEach(a => {
      const nombre = nombreArticulo(a.n);
      const estado = estados[a.estado] || a.estado;
      selector.add(new Option(`${nombre} · ${estado}`, a.n));
      const boton = document.createElement("button");
      // El selector da acceso por teclado a todos los artículos en una sola parada.
      boton.tabIndex = -1;
      botones.set(a.n, boton);
      boton.className = a.estado;
      boton.title = `${nombre} · ${estado}`;
      boton.setAttribute("aria-label", boton.title);
      boton.setAttribute("aria-pressed", "false");
      boton.addEventListener("click", () => {
        mapa.querySelectorAll(".activo").forEach(b => {
          b.classList.remove("activo");
          b.setAttribute("aria-pressed", "false");
        });
        selector.value = a.n;
        boton.classList.add("activo");
        boton.setAttribute("aria-pressed", "true");
        const formalizado = a.estado === "formalizado";
        const enlaces = a.modulos.map(archivo =>
          `<a href="${modulo}${encodeURIComponent(archivo)}">${escapar(archivo)}</a>`);
        ficha.innerHTML = `<h3>${escapar(nombre)}</h3>
          <span class="etiqueta${formalizado ? "" : " gris"}">${escapar(estado)}</span>
          ${a.nota ? `<p>${escapar(a.nota)}</p>` : ""}
          ${enlaces.length ? `<p>${enlaces.length === 1 ? "Módulo" : "Módulos"} ${enlaces.join(", ")}</p>` : ""}
          ${formalizado && norma.citas_por_articulo ? `<p>${a.citas} ${a.citas === 1 ? "cita verificada" : "citas verificadas"}</p>` : ""}`;
        ficha.scrollIntoView?.({ block: "nearest" });
      });
      mapa.appendChild(boton);
    });
  });

  // Los teoremas de un módulo se pintan al abrirlo.
  document.querySelectorAll(".panel-norma").forEach(panel => {
    const clave = panel.id.replace("panel-", "");
    const modulos = datos.modulos.filter(mod => mod.norma === clave);
    panel.querySelectorAll("details[data-modulo]").forEach(det => {
      det.addEventListener("toggle", () => {
        const caja = det.querySelector(".teoremas");
        if (!det.open || caja.childElementCount) return;
        const mod = modulos[det.dataset.modulo];
        caja.innerHTML = mod.teoremas.length
          ? mod.teoremas.map(t => `<div class="teorema"><span class="mono">${escapar(t.nombre)}</span>${t.doc ? `<p>${escapar(t.doc)}</p>` : ""}<pre>${lean(t.enunciado)}</pre></div>`).join("")
          : `<div class="teorema"><p>Este módulo tiene definiciones y ejemplos, pero todavía no teoremas.</p></div>`;
        caja.insertAdjacentHTML("beforeend", `<p><a href="${datos.repo}/blob/main/${mod.ruta}">Ver el archivo completo</a></p>`);
      });
    });
  });
}

// Interpretaciones: filtro por norma y búsqueda por texto.
if ($("#filtros")) {
  let normaElegida = "todas";
  const normasConInterpretaciones = datos.normas.filter(n => n.resumen.interpretaciones);
  $("#filtros").innerHTML =
    [`<button class="chip" aria-pressed="true" data-clave="todas">Todas</button>`]
      .concat(normasConInterpretaciones.map(n => `<button class="chip" aria-pressed="false" data-clave="${n.clave}">${escapar(n.corto)}</button>`))
      .join("") + `<input class="buscador" id="buscar" type="search" placeholder="Buscar: 118, voto, prisión…" aria-label="Buscar interpretaciones">`;
  function pintar() {
    const texto = $("#buscar").value.trim().toLowerCase();
    $("#filas").innerHTML = datos.interpretaciones
      .filter(i => normaElegida === "todas" || i.clave === normaElegida || i.clave === "todas")
      .filter(i => !texto || `${i.id} ${i.norma} ${i.decision}`.toLowerCase().includes(texto))
      .map(i => `<tr><td class="id">${escapar(i.id)}</td><td>${escapar(i.norma)}</td><td>${escapar(i.decision)}</td><td class="${i.estado === "Abierta" ? "estado-abierta" : ""}">${escapar(i.estado)}</td></tr>`)
      .join("");
  }
  $("#filtros").addEventListener("click", e => {
    if (!e.target.dataset.clave) return;
    normaElegida = e.target.dataset.clave;
    document.querySelectorAll("#filtros .chip").forEach(c => c.setAttribute("aria-pressed", c.dataset.clave === normaElegida));
    pintar();
  });
  $("#buscar").addEventListener("input", pintar);
  pintar();
}
