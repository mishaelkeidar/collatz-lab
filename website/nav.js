(() => {
  const toggle = document.querySelector(".menu-toggle");
  const menu = document.getElementById("primary-navigation");
  if (!toggle || !menu) return;

  const mobileQuery = window.matchMedia("(max-width: 800px)");
  const setOpen = (open) => {
    const shouldOpen = Boolean(open) && mobileQuery.matches;
    toggle.setAttribute("aria-expanded", String(shouldOpen));
    toggle.setAttribute("aria-label", shouldOpen ? "Close navigation menu" : "Open navigation menu");
    menu.classList.toggle("is-open", shouldOpen);
  };

  toggle.addEventListener("click", () => {
    setOpen(toggle.getAttribute("aria-expanded") !== "true");
  });
  menu.addEventListener("click", (event) => {
    if (event.target.closest("a")) setOpen(false);
  });
  document.addEventListener("keydown", (event) => {
    if (event.key === "Escape" && toggle.getAttribute("aria-expanded") === "true") {
      setOpen(false);
      toggle.focus();
    }
  });
  document.addEventListener("pointerdown", (event) => {
    if (!event.target.closest(".topbar") && toggle.getAttribute("aria-expanded") === "true") {
      setOpen(false);
    }
  });
  mobileQuery.addEventListener("change", () => setOpen(false));
})();
