"use strict";

// Progressive enhancement: navigation, statements and downloads are static HTML.
const roleData = document.querySelector("[data-roles]");
if (roleData) {
  const roles = JSON.parse(roleData.dataset.roles);
  roleData.querySelectorAll("[data-role]").forEach((button) => {
    button.addEventListener("click", () => {
      roleData.querySelectorAll("[data-role]").forEach((other) => other.setAttribute("aria-pressed", String(other === button)));
      const [name, description] = roles[Number(button.dataset.role)];
      document.querySelector("#role-name").textContent = name;
      document.querySelector("#role-description").textContent = description;
    });
  });
}

const cases = {
  rank: [
    ["‖A − UUᵀA‖ꜰ ≤ (1 + ε) ‖A − Aₖ‖ꜰ", "An algorithmic accuracy guarantee", "The success event must include existence of a valid output, as well as its approximation quality."],
    ["A = 0, k = 1\nn = 1 ⇒ α = k log(n) / ε² = 0", "Compilation leaves a semantic gap", "The first case admits no valid output. The second makes the source expression log(α) undefined, even though Lean assigns a value to log(0)."],
    ["k ≤ rank(A)\nα = k log(n) / ε² > 0", "Restore the intended domain", "The rank restriction and logarithm-domain condition recover the intended domain of the computational guarantee."],
  ],
  sampling: [
    ["Source claim: E(p*) ≤ E(q) for every admissible q", "A claim about exact expected error", "This claim is false on the stated probability domain, which allows zero probability on nonzero matrix contributions."],
    ["A = [1, 1], B = [1, −1]ᵀ, c = 1\nE((½, ½)) = 4  >  E((1, 0)) = 1", "A concrete counterexample", "The exact product is zero. Norm-proportional sampling returns ±2, whereas the admissible alternative returns 1. Their squared errors are therefore 4 and 1."],
    ["qᵢ > 0 whenever A[:,i] B[i,:] ≠ 0", "A missing support condition", "The source omits this restriction. The counterexample disproves the optimality claim as stated. Confirmed source inconsistencies block acceptance. The original claim is retained as a diagnostic case."],
  ],
};
document.querySelectorAll("[data-case]").forEach((button) => {
  button.addEventListener("click", () => {
    const name = button.dataset.case;
    document.querySelectorAll(`[data-case="${name}"]`).forEach((other) => other.setAttribute("aria-pressed", String(other === button)));
    const [formula, title, text] = cases[name][Number(button.dataset.step)];
    const panel = document.getElementById(`${name}-case`);
    panel.querySelector(".case-formula").textContent = formula;
    panel.querySelector("h4").textContent = title;
    panel.querySelector("p").textContent = text;
  });
});

const filters = document.querySelector("#filters");
if (filters) {
  const search = document.querySelector("#search");
  const selects = ["domain", "source", "kind"].map((id) => document.getElementById(id));
  const normalize = (value) => value.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
  const rows = [...document.querySelectorAll("[data-statement]")];
  const validValue = (select, value) => [...select.options].some((o) => o.value === value) ? value : "all";
  const restore = () => {
    const params = new URLSearchParams(location.search);
    search.value = params.get("q") || "";
    selects.forEach((select) => { select.value = validValue(select, params.get(select.id)); });
  };
  const apply = (updateURL = true) => {
    const words = normalize(search.value).trim().split(/\s+/).filter(Boolean);
    let count = 0;
    rows.forEach((row) => {
      const match = words.every((word) => row.dataset.search.includes(word)) &&
        selects.every((select) => select.value === "all" || select.value === row.dataset[select.id]);
      row.hidden = !match;
      if (match) count += 1;
    });
    document.querySelector("#result-count").textContent = `Showing ${count} of ${rows.length} statements`;
    document.querySelector("#no-results").hidden = count !== 0;
    if (updateURL) {
      const url = new URL(location.href);
      ["q", "domain", "source", "kind", "outcome"].forEach((key) => url.searchParams.delete(key));
      if (search.value.trim()) url.searchParams.set("q", search.value.trim());
      selects.forEach((select) => { if (select.value !== "all") url.searchParams.set(select.id, select.value); });
      history.replaceState(null, "", url);
    }
  };
  restore();
  apply();
  search.addEventListener("input", () => apply());
  selects.forEach((select) => select.addEventListener("change", () => apply()));
  filters.addEventListener("submit", (event) => { event.preventDefault(); apply(); });
  filters.addEventListener("reset", (event) => {
    event.preventDefault();
    search.value = "";
    selects.forEach((select) => { select.value = "all"; });
    apply();
  });
  document.querySelector("#clear-filters").addEventListener("click", () => { filters.reset(); search.focus(); });
  addEventListener("popstate", () => { restore(); apply(false); });
  // Preserve filters when following the explicit return link, even without bfcache.
  rows.forEach((row) => row.querySelector("h2 a").addEventListener("click", () => {
    try { sessionStorage.setItem("farms-explorer-return", JSON.stringify({ path: location.pathname + location.search, y: scrollY })); } catch { /* Storage may be disabled. */ }
  }));
  try {
    const saved = JSON.parse(sessionStorage.getItem("farms-explorer-return") || "null");
    if (saved && saved.path === location.pathname + location.search) {
      requestAnimationFrame(() => scrollTo({ top: saved.y, behavior: "instant" }));
    }
  } catch { /* Native history still works. */ }
}
document.querySelectorAll(".back-to-list").forEach((link) => {
  try {
    const saved = JSON.parse(sessionStorage.getItem("farms-explorer-return") || "null");
    if (!saved) return;
    const target = new URL(saved.path, location.origin);
    const expected = new URL(link.href);
    if (target.origin === location.origin && target.pathname === expected.pathname) link.href = target.href;
  } catch { /* Keep the static relative link. */ }
});

async function copyText(button, value) {
  const status = button.closest("section").querySelector(".copy-status");
  try {
    if (!navigator.clipboard) throw new Error("Clipboard unavailable");
    await navigator.clipboard.writeText(value);
    if (status) status.textContent = "Copied to clipboard.";
  } catch {
    // Honest, selectable fallback for file:// and browsers without clipboard access.
    if (!status) return;
    status.textContent = "Clipboard unavailable. Select and copy the text below:";
    const text = document.createElement("textarea");
    text.readOnly = true;
    text.value = value;
    text.setAttribute("aria-label", "Text to copy manually");
    text.style.width = "100%";
    text.rows = 3;
    status.append(text);
    text.focus();
    text.select();
  }
}
document.querySelectorAll("[data-copy-link]").forEach((button) => button.addEventListener("click", () => copyText(button, location.href)));
document.querySelectorAll("[data-copy-code]").forEach((button) => button.addEventListener("click", () => copyText(button, document.querySelector("#lean-code").textContent)));

document.querySelectorAll("[data-copy-citation]").forEach((button) => button.addEventListener("click", () => copyText(button, document.querySelector("#citation-code").textContent)));
