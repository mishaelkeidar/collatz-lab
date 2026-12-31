(() => {
  const $ = (id) => document.getElementById(id);
  const repo = "mishaelkeidar/collatz-lab";
  const fmt = (v) => Number(v).toLocaleString("en-US");
  const state = (run) => run.conclusion === "success" ? ["success","ok"] :
    run.conclusion === "failure" || run.conclusion === "cancelled" ? [run.conclusion,"bad"] :
    run.status === "completed" ? [run.conclusion || "completed","wait"] : [run.status,"wait"];

  function renderPerformance(snapshot) {
    const runs = snapshot.lean.latest_performance_report.runs || [];
    const baseline = snapshot.lean.performance_baseline_seconds || {};
    const latest = runs[0];
    $("summary").innerHTML = "";
    const cards = [
      ["LATEST LEAN TARGET", latest ? fmt(latest.seconds) + " s" : "Unavailable", latest ? latest.target + " · " + latest.status : "No run recorded"],
      ["WARNING ENTRIES", fmt(snapshot.lean.warning_latest.entries), "Latest recorded warning scan"],
      ["RESEARCH CLAIMS", fmt(snapshot.research.claim_count), snapshot.research.claim_snapshot_current ? "Snapshot matches latest STATUS.md revision" : "STALE SNAPSHOT · STATUS.md has newer changes"]
    ];
    cards.forEach(([label,value,note]) => {
      const card=document.createElement("article");card.className="dash-card";
      const l=document.createElement("div");l.className="dash-label";l.textContent=label;
      const v=document.createElement("div");v.className="dash-value";v.textContent=value;
      const n=document.createElement("p");n.className="dash-note";n.textContent=note;
      card.append(l,v,n);$("summary").append(card);
    });
    const table=document.createElement("table");table.className="dash-table";
    table.innerHTML="<thead><tr><th>MEASURE</th><th>SECONDS</th><th>STATUS / CONTEXT</th></tr></thead>";
    const body=document.createElement("tbody");
    Object.entries(baseline).forEach(([name,value])=>{const tr=document.createElement("tr");[name,fmt(value),"Recorded baseline"].forEach(v=>{const td=document.createElement("td");td.textContent=v;tr.append(td);});body.append(tr);});
    runs.forEach(run=>{const tr=document.createElement("tr");[run.target,fmt(run.seconds),run.status+" · latest report"].forEach(v=>{const td=document.createElement("td");td.textContent=v;tr.append(td);});body.append(tr);});
    table.append(body);$("perf-rows").replaceChildren(table);
    const history=snapshot.lean.warning_history;
    const canvas=$("warning-chart"),ctx=canvas.getContext("2d"),dpr=window.devicePixelRatio||1,w=Math.max(300,canvas.clientWidth),h=210;
    canvas.width=w*dpr;canvas.height=h*dpr;ctx.scale(dpr,dpr);ctx.clearRect(0,0,w,h);
    const values=history.map(x=>x.entries),max=Math.max(1,...values),pad=22,step=(w-2*pad)/Math.max(1,values.length-1);
    ctx.strokeStyle="#263653";ctx.lineWidth=1;for(let i=0;i<4;i++){const y=pad+(h-2*pad)*i/3;ctx.beginPath();ctx.moveTo(pad,y);ctx.lineTo(w-pad,y);ctx.stroke();}
    ctx.beginPath();values.forEach((v,i)=>{const x=pad+i*step,y=h-pad-(v/max)*(h-2*pad);i?ctx.lineTo(x,y):ctx.moveTo(x,y);});
    ctx.strokeStyle="#62d8f4";ctx.lineWidth=2;ctx.stroke();
    values.forEach((v,i)=>{const x=pad+i*step,y=h-pad-(v/max)*(h-2*pad);ctx.beginPath();ctx.arc(x,y,3,0,Math.PI*2);ctx.fillStyle="#a78bfa";ctx.fill();});
    $("warning-meta").textContent=history.length+" recorded scans · latest "+snapshot.lean.warning_latest.date;
    $("provenance").textContent="Generated "+snapshot.generated_at_utc+" · source commit "+snapshot.source_commit+" · schema "+snapshot.schema_version+" · STATUS last changed "+snapshot.research.status_last_changed_commit.slice(0,7)+" · claim snapshot "+(snapshot.research.claim_snapshot_current?"current":"STALE")+" · "+snapshot.sources.map(s=>s.path+" ["+s.blob_sha.slice(0,7)+"]").join(" · ");
  }

  async function loadSnapshot() {
    try {
      const response=await fetch("./data/metrics.json",{cache:"no-store"});
      if(!response.ok)throw new Error("HTTP "+response.status);
      const snapshot=await response.json();
      if(snapshot.schema_version!=="1.0.0"||snapshot.snapshot_kind!=="generated_read_only_metrics")throw new Error("Unsupported metrics schema");
      renderPerformance(snapshot);
    } catch(error) {
      $("summary").textContent="Published metrics snapshot unavailable. Consult canonical source files.";
      $("perf-rows").textContent="Metrics unavailable: "+error.message;
      $("provenance").textContent="No validated snapshot is available.";
      $("warning-meta").textContent="No warning-history chart available.";
    }
  }

  async function loadLiveRuns() {
    try {
      const response=await fetch("https://api.github.com/repos/"+repo+"/actions/runs?per_page=8",{headers:{Accept:"application/vnd.github+json"}});
      if(!response.ok)throw new Error("GitHub API returned HTTP "+response.status);
      const payload=await response.json(),runs=payload.workflow_runs||[];
      $("live-meta").textContent="Fetched "+runs.length+" recent runs from the public GitHub API · "+new Date().toISOString()+" · read-only";
      if(!runs.length){$("runs").textContent="No workflow runs returned.";return;}
      const table=document.createElement("table");table.className="dash-table";
      table.innerHTML="<thead><tr><th>WORKFLOW</th><th>EVENT</th><th>STATUS</th><th>UPDATED</th><th>LINK</th></tr></thead>";
      const body=document.createElement("tbody");
      runs.forEach(run=>{
        const tr=document.createElement("tr");
        const vals=[run.name,run.event];
        vals.forEach(v=>{const td=document.createElement("td");td.textContent=v||"—";tr.append(td);});
        const st=state(run),td=document.createElement("td"),badge=document.createElement("span");badge.className="dash-state "+st[1];badge.textContent=st[0];td.append(badge);tr.append(td);
        const date=document.createElement("td");date.textContent=new Date(run.updated_at).toLocaleString();tr.append(date);
        const linkCell=document.createElement("td"),a=document.createElement("a");a.href=run.html_url;a.target="_blank";a.rel="noreferrer";a.textContent="Open ↗";linkCell.append(a);tr.append(linkCell);
        body.append(tr);
      });
      table.append(body);$("runs").replaceChildren(table);
    } catch(error) {
      $("live-meta").textContent="Live status unavailable: "+error.message+". This does not indicate a CI failure.";
      $("runs").textContent="Open the GitHub Actions page for authoritative current status.";
    }
  }
  loadSnapshot();
  loadLiveRuns();
  window.addEventListener("resize",()=>loadSnapshot());
})();