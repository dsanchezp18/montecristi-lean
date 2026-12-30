// Menú, desplegables y tema. Lo usan todas las páginas, también leyes.html.
(function () {
  const raiz = document.documentElement;
  const menu = document.getElementById("menu");
  const boton = document.querySelector(".boton-menu");
  const grupos = [...menu.querySelectorAll("details")];

  // La página actual también marca el grupo que la contiene.
  menu.querySelector('.submenu [aria-current="page"]')?.closest("details").classList.add("actual");

  boton.addEventListener("click", () => {
    boton.setAttribute("aria-expanded", menu.classList.toggle("abierto"));
  });

  // Un solo desplegable abierto a la vez; se cierra al hacer clic fuera o con Escape.
  grupos.forEach(grupo => grupo.addEventListener("toggle", () => {
    if (grupo.open) grupos.forEach(otro => { if (otro !== grupo) otro.open = false; });
  }));
  document.addEventListener("click", evento => {
    grupos.forEach(grupo => { if (!grupo.contains(evento.target)) grupo.open = false; });
  });
  document.addEventListener("keydown", evento => {
    const abierto = grupos.find(grupo => grupo.open);
    if (evento.key !== "Escape" || !abierto) return;
    abierto.open = false;
    abierto.querySelector("summary").focus();
  });

  // Tema claro u oscuro: el botón guarda la elección.
  document.getElementById("tema").addEventListener("click", () => {
    const oscuro = raiz.dataset.theme
      ? raiz.dataset.theme === "dark"
      : matchMedia("(prefers-color-scheme: dark)").matches;
    raiz.dataset.theme = oscuro ? "light" : "dark";
    try { localStorage.setItem("tema", raiz.dataset.theme); } catch (error) {}
  });

  // Los enlaces viejos a secciones de la portada llevan a su página.
  const destinos = { como: "como-funciona", avance: "avance", hallazgos: "hallazgos", viene: "proyecciones",
    normas: "normas", interpretaciones: "interpretaciones", metodo: "metodo" };
  const destino = destinos[location.hash.slice(1)];
  if (destino && document.querySelector(".portada")) location.replace(destino + ".html");
})();
