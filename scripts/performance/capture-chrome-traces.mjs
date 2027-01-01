import { createRequire } from "node:module";
import { mkdir, writeFile } from "node:fs/promises";
import { join } from "node:path";

const require = createRequire("/tmp/collatz-trace/package.json");
const { chromium } = require("playwright");
const base = "https://mishaelkeidar.github.io/collatz-lab";
const outputDir = "artifacts/chrome-traces";
await mkdir(outputDir, { recursive: true });

async function capture(name, url, scrollSelector) {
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
    await session.send("Emulation.setCPUThrottlingRate", { rate: 4 });

    await session.send("Tracing.start", {
      transferMode: "ReturnAsStream",
      categories: [
        "devtools.timeline",
        "v8",
        "blink.user_timing",
        "disabled-by-default-devtools.timeline",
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
    await page.close();
    await context.close();
    console.log(`Captured ${name}: ${trace.length} bytes`);
  } finally {
    await browser.close();
  }
}

await capture("homepage-mobile", base + "/", "#spatial-canvas");
await capture("dashboard-mobile", base + "/dashboard.html", null);
