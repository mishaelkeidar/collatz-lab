import { createRequire } from "node:module";
import { mkdir, writeFile } from "node:fs/promises";
import { join } from "node:path";

const require = createRequire("/tmp/collatz-trace/package.json");
const { chromium } = require("playwright");
const base = "https://mishaelkeidar.github.io/collatz-lab";
const outputDir = "artifacts/chrome-traces";
await mkdir(outputDir, { recursive: true });

async function capture(name, url, scrollSelector, { blockSpatial = false } = {}) {
  const browser = await chromium.launch({ headless: true });
  try {
    const context = await browser.newContext({
      viewport: { width: 412, height: 823 },
      deviceScaleFactor: 1.75,
      isMobile: true,
      hasTouch: true,
      userAgent: "Mozilla/5.0 (Linux; Android 11; Mobile) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36"
    });
    const page = await context.newPage();
    const session = await context.newCDPSession(page);
    if (blockSpatial) {
      await page.route("**/spatial.js", route => route.abort());
    }
    await session.send("Emulation.setCPUThrottlingRate", { rate: 4 });

    await session.send("Tracing.start", {
      transferMode: "ReturnAsStream",
      categories: [
        "devtools.timeline",
        "v8",
        "blink.user_timing",
        "disabled-by-default-devtools.timeline",
        "disabled-by-default-devtools.timeline.invalidationTracking",
        "disabled-by-default-v8.cpu_profiler"
      ].join(",")
    });

    await page.goto(url, { waitUntil: "load", timeout: 60000 });
    await page.waitForTimeout(1500);
    if (scrollSelector) {
      await page.locator(scrollSelector).evaluate(element => element.parentElement.scrollIntoView({ block: "center" }));
      await page.waitForTimeout(2500);
    } else {
      await page.waitForTimeout(2500);
    }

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
    await writeFile(join(outputDir, name + ".trace.json"), trace);

    const domSnapshot = await session.send("DOMSnapshot.captureSnapshot", { computedStyles: [] });
    await writeFile(join(outputDir, name + ".dom-snapshot.json"), JSON.stringify(domSnapshot));

    const inventory = await page.evaluate(() => {
      const meaningful = value => value && value !== "none" && value !== "normal" && value !== "auto";
      const summarize = root => {
        const elements = [root, ...root.querySelectorAll("*")];
        const tags = {};
        const effects = {
          filters: 0,
          backdropFilters: 0,
          shadows: 0,
          transforms: 0,
          stickyOrFixed: 0,
          containment: 0,
          contentVisibility: 0,
          willChange: 0
        };
        for (const element of elements) {
          tags[element.tagName] = (tags[element.tagName] || 0) + 1;
          const style = getComputedStyle(element);
          if (meaningful(style.filter)) effects.filters++;
          if (meaningful(style.backdropFilter) || meaningful(style.webkitBackdropFilter)) effects.backdropFilters++;
          if (meaningful(style.boxShadow)) effects.shadows++;
          if (meaningful(style.transform)) effects.transforms++;
          if (style.position === "sticky" || style.position === "fixed") effects.stickyOrFixed++;
          if (meaningful(style.contain)) effects.containment++;
          if (style.contentVisibility && style.contentVisibility !== "visible") effects.contentVisibility++;
          if (meaningful(style.willChange)) effects.willChange++;
        }
        const rect = root.getBoundingClientRect();
        return {
          selector: root.id ? "#" + root.id : root.tagName.toLowerCase() + (root.classList.length ? "." + [...root.classList].join(".") : ""),
          tag: root.tagName,
          descendants: elements.length - 1,
          height: Math.round(rect.height),
          top: Math.round(rect.top + scrollY),
          tags,
          effects,
          canvases: root.querySelectorAll("canvas").length,
          images: root.querySelectorAll("img").length
        };
      };
      const blocks = [...document.querySelectorAll("main > section, main > div, header, footer")].map(summarize);
      return {
        url: location.href,
        viewport: { width: innerWidth, height: innerHeight, devicePixelRatio },
        document: {
          elementCount: document.querySelectorAll("*").length,
          height: document.documentElement.scrollHeight,
          canvases: document.querySelectorAll("canvas").length,
          images: document.querySelectorAll("img").length
        },
        blocks
      };
    });
    await writeFile(join(outputDir, name + ".dom-inventory.json"), JSON.stringify(inventory, null, 2));
    await page.close();
    await context.close();
    console.log(`Captured ${name}: ${trace.length} bytes`);
  } finally {
    await browser.close();
  }
}

await capture("homepage-mobile", base + "/", "#spatial-canvas");
await capture("dashboard-mobile", base + "/dashboard.html", null);

// Controlled diagnostic A/B: keep the page and device conditions identical,
// but block only spatial.js in the control runs. This is test instrumentation;
// it does not change the deployed site or its production behavior.
for (let i = 1; i <= 3; i++) {
  await capture(`homepage-ab-enabled-${i}`, base + "/", "#spatial-canvas");
  await capture(`homepage-ab-no-spatial-${i}`, base + "/", "#spatial-canvas", { blockSpatial: true });
}
