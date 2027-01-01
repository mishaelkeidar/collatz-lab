import { createRequire } from "node:module";
import { mkdir, writeFile } from "node:fs/promises";
import { join } from "node:path";

const require = createRequire("/tmp/collatz-trace/package.json");
const { chromium } = require("playwright");
const base = "https://mishaelkeidar.github.io/collatz-lab/";
const outputDir = "artifacts/chrome-traces";
await mkdir(outputDir, { recursive: true });

const candidateCss = `
  #research { content-visibility: auto; contain-intrinsic-size: auto 1620px; }
  #claims { content-visibility: auto; contain-intrinsic-size: auto 2655px; }
  #notation { content-visibility: auto; contain-intrinsic-size: auto 2095px; }
`;

async function runVariant(browser, variant, iteration) {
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
    window.__perf = { longTasks: [], cls: 0, shifts: [] };
    try {
      new PerformanceObserver(list => {
        for (const entry of list.getEntries()) window.__perf.longTasks.push(entry.duration);
      }).observe({ type: "longtask", buffered: true });
      new PerformanceObserver(list => {
        for (const entry of list.getEntries()) {
          if (!entry.hadRecentInput) window.__perf.cls += entry.value;
          window.__perf.shifts.push({ value: entry.value, hadRecentInput: entry.hadRecentInput });
        }
      }).observe({ type: "layout-shift", buffered: true });
    } catch {}
  });
  if (variant === "content-visibility") {
    await page.route("**/styles.css", async route => {
      const response = await route.fetch();
      const body = await response.text();
      await route.fulfill({ response, body: body + "\\n" + candidateCss });
    });
  }

  await session.send("Tracing.start", {
    transferMode: "ReturnAsStream",
    categories: ["devtools.timeline", "blink.user_timing", "disabled-by-default-devtools.timeline"].join(",")
  });
  await page.goto(base, { waitUntil: "load", timeout: 60000 });
  await page.waitForTimeout(900);
  const initial = await page.evaluate(() => ({
    domReady: performance.getEntriesByType("navigation")[0]?.domContentLoadedEventEnd ?? 0,
    load: performance.getEntriesByType("navigation")[0]?.loadEventEnd ?? 0,
    height: document.documentElement.scrollHeight,
    elementCount: document.querySelectorAll("*").length,
    supported: CSS.supports("content-visibility", "auto")
  }));

  const scrolls = [];
  for (const selector of ["#research", "#claims", "#notation", "#lab", "#explore"]) {
    const result = await page.locator(selector).evaluate(async element => {
      const start = performance.now();
      element.scrollIntoView({ block: "start", behavior: "instant" });
      await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(() => requestAnimationFrame(resolve))));
      return { durationMs: performance.now() - start, top: Math.round(element.getBoundingClientRect().top) };
    });
    scrolls.push({ selector, ...result });
    await page.waitForTimeout(120);
  }
  const accessibility = await page.locator("#claims a").first().evaluate(element => {
    element.focus();
    return document.activeElement === element;
  });
  const runtime = await page.evaluate(() => ({
    cls: window.__perf.cls,
    longTaskCount: window.__perf.longTasks.length,
    longTaskMs: window.__perf.longTasks.reduce((a, b) => a + b, 0),
    maxLongTaskMs: Math.max(0, ...window.__perf.longTasks),
    shifts: window.__perf.shifts,
    finalHeight: document.documentElement.scrollHeight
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
  const traceData = JSON.parse(trace);
  const layout = traceData.traceEvents.filter(event =>
    event.ph === "X" && (event.name === "Layout" || event.name === "UpdateLayoutTree")
  );
  const layoutMetrics = {
    eventCount: layout.length,
    totalMs: layout.reduce((sum, event) => sum + (event.dur || 0) / 1000, 0),
    maxEventMs: Math.max(0, ...layout.map(event => (event.dur || 0) / 1000))
  };
  await context.close();
  return { variant, iteration, initial, scrolls, accessibility, runtime, layoutMetrics };
}

const browser = await chromium.launch({ headless: true });
try {
  const results = [];
  for (let i = 1; i <= 5; i++) {
    for (const variant of (i % 2 ? ["baseline", "content-visibility"] : ["content-visibility", "baseline"])) {
      results.push(await runVariant(browser, variant, i));
    }
  }
  const summary = ["baseline", "content-visibility"].map(variant => {
    const rows = results.filter(result => result.variant === variant);
    const median = values => {
      const sorted = [...values].sort((a, b) => a - b);
      return sorted[Math.floor(sorted.length / 2)];
    };
    return {
      variant,
      runs: rows.length,
      medianLoadMs: median(rows.map(row => row.initial.load)),
      medianLayoutMs: median(rows.map(row => row.layoutMetrics.totalMs)),
      medianMaxLayoutEventMs: median(rows.map(row => row.layoutMetrics.maxEventMs)),
      medianCls: median(rows.map(row => row.runtime.cls)),
      medianLongTaskMs: median(rows.map(row => row.runtime.longTaskMs)),
      medianMaxLongTaskMs: median(rows.map(row => row.runtime.maxLongTaskMs)),
      medianScrollTotalMs: median(rows.map(row => row.scrolls.reduce((sum, item) => sum + item.durationMs, 0))),
      medianFinalHeight: median(rows.map(row => row.runtime.finalHeight)),
      allKeyboardFocusPassed: rows.every(row => row.accessibility),
      allCssSupported: rows.every(row => row.initial.supported)
    };
  });
  const report = { environment: { viewport: "412x823", dpr: 1.75, cpuThrottle: 4, browser: "Playwright Chromium" }, summary, results };
  await writeFile(join(outputDir, "content-visibility-ab-report.json"), JSON.stringify(report, null, 2));
  console.log(JSON.stringify(summary, null, 2));
} finally {
  await browser.close();
}
