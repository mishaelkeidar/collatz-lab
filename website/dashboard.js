(() => {
  "use strict";
  const $ = (id) => document.getElementById(id);
  const repo = "mishaelkeidar/collatz-lab";
  const LIVE_REFRESH_MS = 5 * 60_000;
  const fmt = (value) => Number(value).toLocaleString("en-US");
  let liveRequest = null;
  let currentSnapshot = null;

  const statusFor = (run) => {
    if (run.status !== "completed") return [run.status || "unknown", "wait"];
    if (run.conclusion === "success") return ["success", "ok"];
    if (["failure", "cancelled", "timed_out", "action_required"].includes(run.conclusion)) return [run.conclusion, "bad"];
    return [run.conclusion || "completed", "wait"];
  };

  function makeTable(headers, rows) {
    const wrap = document.createElement("div");
    wrap.className = "dash-table-wrap";
    wrap.tabIndex = 0;
    wrap.setAttribute("role", "region");
    wrap.setAttribute("aria-label", headers.join(", ") + " table; scroll horizontally if needed");
    const table = document.createElement("table");
    table.className = "dash-table";
    const thead = document.createElement("thead");
    const headerRow = document.createElement("tr");
    headers.forEach((header) => {
      const th = document.createElement("th");
      th.scope = "col";
      th.textContent = header;
      headerRow.append(th);
    });
    thead.append(headerRow);
    const tbody = document.createElement("tbody");
    rows.forEach((row) => {
      const tr = document.createElement("tr");
      row.forEach((value) => {
        const td = document.createElement("td");
        if (value instanceof Node) td.append(value);
        else td.textContent = String(value ?? "—");
        tr.append(td);
      });
      tbody.append(tr);
    });
    table.append(thead, tbody);
    wrap.append(table);
    return wrap;
  }

  function drawWarningChart(history) {
    const canvas = $("warning-chart");
    const ctx = canvas.getContext("2d");
    if (!ctx) {
      $("warning-meta").textContent = "Chart rendering is unavailable in this browser; the data table remains available.";
      return;
    }
    const dpr = window.devicePixelRatio || 1;
    const width = Math.max(300, canvas.clientWidth);
    const height = 230;
    canvas.width = Math.round(width * dpr);
    canvas.height = Math.round(height * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, width, height);

    const values = history.map((item) => Number(item.entries));
    const maxValue = Math.max(1, ...values);
    const yMax = Math.ceil(maxValue / 10) * 10 || 10;
    const left = 48, right = 14, top = 14, bottom = 42;
    const plotWidth = width - left - right;
    const plotHeight = height - top - bottom;
    ctx.font = "10px monospace";
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";
    for (let tick = 0; tick <= 4; tick++) {
      const value = yMax * tick / 4;
      const y = top + plotHeight - plotHeight * tick / 4;
      ctx.strokeStyle = "#263653";
      ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(left, y); ctx.lineTo(width - right, y); ctx.stroke();
      ctx.fillStyle = "#91a4c2";
      ctx.fillText(fmt(value), left - 8, y);
    }

    const xAt = (index) => history.length < 2 ? left + plotWidth / 2 : left + plotWidth * index / (history.length - 1);
    const yAt = (value) => top + plotHeight - plotHeight * value / yMax;
    ctx.beginPath();
    values.forEach((value, index) => {
      const x = xAt(index), y = yAt(value);
      if (index === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
    });
    ctx.strokeStyle = "#62d8f4";
    ctx.lineWidth = 2;
    ctx.stroke();

    values.forEach((value, index) => {
      const x = xAt(index), y = yAt(value);
      ctx.beginPath(); ctx.arc(x, y, 3.5, 0, Math.PI * 2);
      ctx.fillStyle = "#a78bfa"; ctx.fill();
    });

    const labelIndexes = [...new Set([0, Math.floor((history.length - 1) / 2), history.length - 1])];
    ctx.textAlign = "center";
    ctx.textBaseline = "top";
    ctx.fillStyle = "#91a4c2";
    labelIndexes.forEach((index) => {
      const date = String(history[index].date || "").slice(0, 10);
      ctx.fillText(date, xAt(index), top + plotHeight + 12);
    });
  }

  function renderPerformance(snapshot) {
    const report = snapshot.lean.latest_performance_report;
    const runs = Array.isArray(report.runs) ? report.runs : [];
    const baseline = snapshot.lean.performance_baseline_seconds || {};
    const latest = runs[0] || null;
    const summary = $("summary");
    summary.replaceChildren();

    const cards = [
      ["LATEST LEAN TARGET", latest ? fmt(latest.seconds) + " s" : "Unavailable", latest ? latest.target + " · " + latest.status : "No run recorded"],
      ["WARNING ENTRIES", fmt(snapshot.lean.warning_latest.entries), "Latest recorded parser scan"],
      ["RESEARCH CLAIMS", fmt(snapshot.research.claim_count), snapshot.research.claim_snapshot_current ? "Claim snapshot matches latest STATUS.md change" : "STALE SNAPSHOT · STATUS.md has newer changes"]
    ];
    cards.forEach(([label, value, note]) => {
      const card = document.createElement("article"); card.className = "dash-card";
      const heading = document.createElement("div"); heading.className = "dash-label"; heading.textContent = label;
      const metric = document.createElement("div"); metric.className = "dash-value"; metric.textContent = value;
      const detail = document.createElement("p"); detail.className = "dash-note"; detail.textContent = note;
      card.append(heading, metric, detail); summary.append(card);
    });

    const baselineRows = Object.entries(baseline).map(([target, seconds]) => [target, fmt(seconds)]);
    const latestRows = runs.map((run) => [run.target, fmt(run.seconds), run.status || "unspecified"]);
    const sections = [];
    if (baselineRows.length) {
      const heading = document.createElement("h3"); heading.className = "dash-subheading"; heading.textContent = "Recorded baseline (historical reference)";
      sections.push(heading, makeTable(["Baseline target", "Seconds"], baselineRows));
    }
    if (latestRows.length) {
      const heading = document.createElement("h3"); heading.className = "dash-subheading"; heading.textContent = "Latest recorded report";
      sections.push(heading, makeTable(["Report target", "Seconds", "Recorded status"], latestRows));
    }
    if (!sections.length) {
      const empty = document.createElement("p"); empty.textContent = "No performance measurements are available in this snapshot.";
      sections.push(empty);
    }
    $("perf-rows").replaceChildren(...sections);

    const history = Array.isArray(snapshot.lean.warning_history) ? snapshot.lean.warning_history : [];
    drawWarningChart(history);
    $("warning-meta").textContent = history.length + " recorded scans · latest " + (snapshot.lean.warning_latest.date || "date unavailable");
    $("warning-data").replaceChildren(makeTable(
      ["Scan date", "Warning entries", "Occurrences", "Critical"],
      history.map((item) => [item.date, fmt(item.entries), fmt(item.occurrences), fmt(item.critical)])
    ));
    const provenance = [
      "Generated " + snapshot.generated_at_utc,
      "source commit " + snapshot.source_commit,
      "schema " + snapshot.schema_version,
      "STATUS last changed " + snapshot.research.status_last_changed_commit.slice(0, 7),
      "claim snapshot " + (snapshot.research.claim_snapshot_current ? "current" : "STALE"),
      ...snapshot.sources.map((source) => source.path + " [" + source.blob_sha.slice(0, 7) + "]")
    ];
    $("provenance").textContent = provenance.join(" · ");
  }

  async function loadSnapshot() {
    try {
      const response = await fetch("./data/metrics.json", { cache: "no-store" });
      if (!response.ok) throw new Error("HTTP " + response.status);
      const snapshot = await response.json();
      if (snapshot.schema_version !== "1.0.0" || snapshot.snapshot_kind !== "generated_read_only_metrics") {
        throw new Error("Unsupported metrics schema");
      }
      currentSnapshot = snapshot;
      renderPerformance(snapshot);
    } catch (error) {
      $("summary").textContent = "Published metrics snapshot unavailable. Consult canonical source files.";
      $("perf-rows").textContent = "Metrics unavailable: " + error.message;
      $("provenance").textContent = "No validated snapshot is available.";
      $("warning-meta").textContent = "No warning-history chart available.";
      $("warning-data").textContent = "";
    }
  }

  async function loadLiveRuns() {
    if (liveRequest) return liveRequest;
    liveRequest = (async () => {
      const refresh = $("live-refresh");
      refresh.textContent = "Refreshing…";
      try {
        const response = await fetch("https://api.github.com/repos/" + repo + "/actions/runs?per_page=8", {
          cache: "no-store",
          headers: { Accept: "application/vnd.github+json" }
        });
        if (!response.ok) throw new Error("GitHub API returned HTTP " + response.status);
        const payload = await response.json();
        const runs = payload.workflow_runs || [];
        $("live-meta").textContent = "Public GitHub Actions API · last checked " + new Date().toLocaleTimeString() + " · refreshes every 5 minutes";
        if (!runs.length) {
          $("runs").textContent = "No workflow runs returned by GitHub.";
          return;
        }
        const rows = runs.map((run) => {
          const [label, tone] = statusFor(run);
          const badge = document.createElement("span");
          badge.className = "dash-state " + tone;
          badge.textContent = label;
          const link = document.createElement("a");
          link.href = run.html_url;
          link.target = "_blank";
          link.rel = "noopener noreferrer";
          link.textContent = "Open ↗";
          return [run.name, run.event, badge, new Date(run.updated_at).toLocaleString(), link];
        });
        $("runs").replaceChildren(makeTable(["Workflow", "Event", "Status", "Updated", "Run"], rows));
      } catch (error) {
        $("live-meta").textContent = "Live status unavailable: " + error.message + ". This does not indicate a CI failure.";
        $("runs").textContent = "Open the GitHub Actions page for authoritative current status.";
      } finally {
        refresh.textContent = "Refresh now";
        liveRequest = null;
      }
    })();
    return liveRequest;
  }

  let resizeFrame = null;
  window.addEventListener("resize", () => {
    if (resizeFrame !== null) cancelAnimationFrame(resizeFrame);
    resizeFrame = requestAnimationFrame(() => {
      resizeFrame = null;
      if (currentSnapshot) drawWarningChart(currentSnapshot.lean.warning_history || []);
    });
  });
  document.addEventListener("visibilitychange", () => {
    if (document.visibilityState === "visible") loadLiveRuns();
  });
  $("live-refresh").addEventListener("click", loadLiveRuns);
  loadSnapshot();
  loadLiveRuns();
  window.setInterval(() => {
    if (document.visibilityState === "visible") loadLiveRuns();
  }, LIVE_REFRESH_MS);
})();