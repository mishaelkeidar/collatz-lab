import { createRequire } from "node:module";
import { mkdir, writeFile } from "node:fs/promises";
import { join } from "node:path";

const require = createRequire("/tmp/collatz-trace/package.json");
const { chromium } = require("playwright");
const base = "https://mishaelkeidar.github.io/collatz-lab/";
const outputDir = "artifacts/chrome-traces";
await mkdir(outputDir, { recursive: true });

const loader = `<script>
(() => {
  let requested = false;
  const loadSpatial = () => {
    if (requested) return;
    requested = true;
    const script = document.createElement("script");
    script.src = "./spatial.js";
    script.onload = () => window.dispatchEvent(new Event("collatz-spatial-ready"));
    document.head.append(script);
  };
  const lab = document.getElementById("lab");
  if (!lab || !("IntersectionObserver" in window)) {
    loadSpatial();
    return;
  }
  const observer = new IntersectionObserver(entries => {
    if (entries.some(entry => entry.isIntersecting)) {
      observer.disconnect();
      loadSpatial();
    }
  }, { rootMargin: "300px 0px" });
  observer.observe(lab);
})();
</script>`;

async function run(browser, variant, iteration) {
  const context = await browser.newContext({
    viewport: { width: 412, height: 823 },
    deviceScaleFactor: 1.75,
    isMobile: true,
    hasTouch: true,
    userAgent: "Mozilla/5.0 (Linux; Android 11; Mobile) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36"
  });
  const page = await context.newPage();
  const session = await context.newCDPSession(page);
  await session.send("Emulation.setCPUThrottlingRate", { rate: 4 });
  await page.addInitScript(() => {
    window.__spatialPerf = { longTasks: [], readyAt: null };
    try {
      new PerformanceObserver(list => {
        for (const entry of list.getEntries()) window.__spatialPerf.longTasks.push(entry.duration);
      }).observe({ type: "longtask", buffered: true });
      window.addEventListener("collatz-spatial-ready", () => {
        window.__spatialPerf.readyAt = performance.now();
      });
    } catch {}
  });

  if (variant === "lazy") {
    await page.route("**/*", async route => {
      const request = route.request();
      const url = new URL(request.url());
      if (request.isNavigationRequest() && url.pathname.endsWith("/collatz-lab/")) {
        const response = await route.fetch();
        let body = await response.text();
        body = body.replace('<script src="./spatial.js" defer></script>', loader);
        await route.fulfill({ response, body });
        return;
      }
      if (url.pathname.endsWith("/app.js")) {
        const response = await route.fetch();
        let body = await response.text();
        body = body.replace("  run();\n  loadClaims();", `  window.addEventListener("collatz-spatial-ready", () => {
    if (window.CollatzSpatial) {
      window.CollatzSpatial.setTrajectory(state.values, (index) => {
        state.current = index;
        updateMetrics();
      });
    }
  });
  run();
  loadClaims();`);
        await route.fulfill({ response, body });
        return;
      }
      await route.continue();
    });
  }

  await session.send("Tracing.start", {
    transferMode: "ReturnAsStream",
    categories: ["devtools.timeline", "blink.user_timing", "disabled-by-default-devtools.timeline"].join(",")
  });
  await page.goto(base, { waitUntil: "load", timeout: 60000 });
  await page.waitForTimeout(1000);
  const startup = await page.evaluate(() => ({
    loadMs: performance.getEntriesByType("navigation")[0]?.loadEventEnd ?? 0,
    spatialResourceLoaded: performance.getEntriesByType("resource").some(entry => entry.name.endsWith("/spatial.js")),
    longTaskCount: window.__spatialPerf.longTasks.length,
    longTaskMs: window.__spatialPerf.longTasks.reduce((sum, value) => sum + value, 0),
    maxLongTaskMs: Math.max(0, ...window.__spatialPerf.longTasks)
  }));

  await page.locator("#lab").scrollIntoViewIfNeeded();
  await page.waitForFunction(() => window.CollatzSpatial && window.__spatialPerf.readyAt !== null, { timeout: 15000 });
  await page.waitForTimeout(500);
  const activated = await page.evaluate(() => ({
    readyAtMs: window.__spatialPerf.readyAt,
    spatialResourceLoaded: performance.getEntriesByType("resource").some(entry => entry.name.endsWith("/spatial.js")),
    longTaskCount: window.__spatialPerf.longTasks.length,
    longTaskMs: window.__spatialPerf.longTasks.reduce((sum, value) => sum + value, 0),
    maxLongTaskMs: Math.max(0, ...window.__spatialPerf.longTasks),
    canvas: {
      width: document.getElementById("spatial-canvas").width,
      height: document.getElementById("spatial-canvas").height,
      visible: !document.getElementById("spatial-canvas").hidden
    }
  }));

  const complete = new Promise(resolve => session.once("Tracing.tracingComplete", resolve));
  await session.send("Tracing.end");
  const { stream } = await complete;
  let trace = "";
  while (true) {
    const chunk = await session.send("IO.read", { handle: stream });
    trace += chunk.data;
    if (chunk.eof) break;
  }
  await session.send("IO.close", { handle: stream });
  const events = JSON.parse(trace).traceEvents;
  const spatialScripts = events.filter(event =>
    event.ph === "X" && event.name === "EvaluateScript" &&
    event.args?.data?.url?.endsWith("/spatial.js")
  ).map(event => ({ durationMs: (event.dur || 0) / 1000, ts: event.ts }));
  const spatialCallbacks = events.filter(event =>
    event.ph === "X" && event.name === "FunctionCall" &&
    event.args?.data?.url?.endsWith("/spatial.js")
  ).map(event => ({
    functionName: event.args.data.functionName,
    durationMs: (event.dur || 0) / 1000
  }));
  const totals = {};
  for (const name of ["Layout", "UpdateLayoutTree", "Paint", "Commit", "RasterTask", "GPUTask"]) {
    const rows = events.filter(event => event.ph === "X" && event.name === name);
    totals[name] = {
      count: rows.length,
      totalMs: rows.reduce((sum, event) => sum + (event.dur || 0) / 1000, 0),
      maxMs: Math.max(0, ...rows.map(event => (event.dur || 0) / 1000))
    };
  }
  await context.close();
  return { variant, iteration, startup, activated, spatialScripts, spatialCallbacks, totals };
}

const browser = await chromium.launch({ headless: true });
try {
  const results = [];
  for (let i = 1; i <= 3; i++) {
    for (const variant of (i % 2 ? ["baseline", "lazy"] : ["lazy", "baseline"])) {
      results.push(await run(browser, variant, i));
    }
  }
  const median = values => {
    const sorted = [...values].sort((a, b) => a - b);
    return sorted[Math.floor(sorted.length / 2)];
  };
  const summary = ["baseline", "lazy"].map(variant => {
    const rows = results.filter(row => row.variant === variant);
    return {
      variant,
      runs: rows.length,
      startupSpatialResourceLoadedRuns: rows.filter(row => row.startup.spatialResourceLoaded).length,
      medianStartupLongTaskMs: median(rows.map(row => row.startup.longTaskMs)),
      medianStartupMaxLongTaskMs: median(rows.map(row => row.startup.maxLongTaskMs)),
      medianSpatialScriptEvaluateMs: median(rows.map(row => row.spatialScripts.reduce((sum, item) => sum + item.durationMs, 0))),
      medianActivationReadyMs: median(rows.map(row => row.activated.readyAtMs)),
      medianActivationLongTaskMs: median(rows.map(row => row.activated.longTaskMs)),
      medianActivationMaxLongTaskMs: median(rows.map(row => row.activated.maxLongTaskMs)),
      medianLayoutMs: median(rows.map(row => row.totals.Layout.totalMs)),
      medianPaintMs: median(rows.map(row => row.totals.Paint.totalMs)),
      medianCommitMs: median(rows.map(row => row.totals.Commit.totalMs)),
      medianRasterMs: median(rows.map(row => row.totals.RasterTask.totalMs)),
      allCanvasesVisible: rows.every(row => row.activated.canvas.visible)
    };
  });
  const report = {
    environment: { viewport: "412x823", dpr: 1.75, cpuThrottle: 4, browser: "Playwright Chromium" },
    note: "Diagnostic-only lazy-loading prototype; it does not modify production files.",
    summary,
    results
  };
  await writeFile(join(outputDir, "spatial-lazy-load-ab-report.json"), JSON.stringify(report, null, 2));
  console.log(JSON.stringify(summary, null, 2));
} finally {
  await browser.close();
}
