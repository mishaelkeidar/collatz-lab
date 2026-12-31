(() => {
  const $ = (id) => document.getElementById(id);
  const input = $("start-number"), runButton = $("run-button"), limitInput = $("step-limit");
  const playButton = $("play-button"), stepButton = $("step-button"), resetButton = $("reset-button"), copyButton = $("copy-button");
  const chart = $("trajectory-chart");
  const state = { values: [], current: 0, timer: null };
  const maxDigits = 100;
  const fmt = (n) => n.toString();
  const logMagnitude = (n) => { const digits=fmt(n); const head=digits.slice(0,14); return Math.log10(Number(head)) + Math.max(0,digits.length-14); };
  const short = (n) => { const s=fmt(n); return s.length>15 ? s.slice(0,7)+"…"+s.slice(-5) : s; };
  function calculate(start, cap) {
    const values=[start]; let n=start;
    for(let i=0;i<cap && n!==1n;i++){ n = n%2n===0n ? n/2n : 3n*n+1n; values.push(n); }
    return {values,reached:values[values.length-1]===1n,peak:values.reduce((a,b)=>a>b?a:b,0n)};
  }
  function setMessage(message, error=false){ const el=$("explorer-message");el.textContent=message;el.style.color=error?"#ff9eaa":"#9aa9c2"; }
  function updateMetrics(){
    const shown=state.current+1, vals=state.values.slice(0,shown);
    $("metric-steps").textContent=String(Math.max(0,shown-1));
    $("metric-peak").textContent=vals.length?short(vals.reduce((a,b)=>a>b?a:b,0n)):"—";
    const done=state.current>=state.values.length-1;
    $("metric-status").textContent=done?(state.values.at(-1)===1n?"REACHED 1":"LIMIT"):"RUNNING";
    $("metric-status").style.color=done?(state.values.at(-1)===1n?"#8de3ba":"#f4c47a"):"#62d8f4";
    drawChart(); drawScene(); renderSequence();
  }
  function renderSequence(){
    const target=$("sequence");target.replaceChildren();
    const end=Math.min(state.current+1,160);
    for(let i=0;i<end;i++){const s=document.createElement("span");s.textContent=short(state.values[i]);if(i===state.current)s.className="active";target.append(s);}
    if(state.values.length>160){const more=document.createElement("span");more.textContent="… "+(state.values.length-160)+" more";target.append(more);}
  }
  function drawChart(){
    const ctx=chart.getContext("2d"),w=chart.width= Math.max(300,chart.clientWidth*devicePixelRatio),h=chart.height=Math.max(150,chart.clientHeight*devicePixelRatio);
    ctx.clearRect(0,0,w,h);if(!state.values.length)return;
    const vals=state.values.slice(0,state.current+1), logs=vals.map(logMagnitude);
    const min=Math.min(...logs),max=Math.max(...logs),pad=16*devicePixelRatio,dx=(w-2*pad)/Math.max(1,vals.length-1);
    ctx.strokeStyle="#263653";ctx.lineWidth=1;for(let i=0;i<4;i++){const y=pad+(h-2*pad)*i/3;ctx.beginPath();ctx.moveTo(pad,y);ctx.lineTo(w-pad,y);ctx.stroke();}
    ctx.beginPath();logs.forEach((v,i)=>{const x=pad+i*dx,y=h-pad-(max===min?.5:(v-min)/(max-min))*(h-2*pad);i?ctx.lineTo(x,y):ctx.moveTo(x,y);});
    ctx.strokeStyle="#62d8f4";ctx.lineWidth=2*devicePixelRatio;ctx.shadowColor="#62d8f4";ctx.shadowBlur=8*devicePixelRatio;ctx.stroke();ctx.shadowBlur=0;
  }
  function drawScene(){ if(window.CollatzSpatial) window.CollatzSpatial.setProgress(state.current); }
  window.addEventListener("resize",drawChart);
  function stop(){if(state.timer){clearInterval(state.timer);state.timer=null;}playButton.textContent="▶ Play";}
  function advance(){if(state.current<state.values.length-1){state.current++;updateMetrics();}else stop();}
  function run(){
    stop();const raw=input.value.trim();
    if(!/^\d+$/.test(raw)||raw.length>maxDigits||BigInt(raw)<1n){setMessage("Enter a positive integer with up to 100 digits.",true);return;}
    const result=calculate(BigInt(raw),Number(limitInput.value));state.values=result.values;state.current=0;
    if(window.CollatzSpatial) window.CollatzSpatial.setTrajectory(state.values,(index)=>{state.current=index;updateMetrics();});
    [playButton,stepButton,resetButton,copyButton].forEach(b=>b.disabled=false);
    setMessage(result.reached?"This trajectory reached 1. A finite observation, not a general proof.": "Calculated "+(result.values.length-1)+" steps. The limit is not evidence of divergence.");
    updateMetrics();
  }
  runButton.addEventListener("click",run);input.addEventListener("keydown",e=>{if(e.key==="Enter")run();});
  limitInput.addEventListener("input",()=>{$("step-limit-value").textContent=limitInput.value;});
  playButton.addEventListener("click",()=>{if(!state.values.length)return;if(state.timer){stop();return;}if(state.current>=state.values.length-1)state.current=0;playButton.textContent="Ⅱ Pause";state.timer=setInterval(advance,120);});
  stepButton.addEventListener("click",()=>{stop();advance();});
  resetButton.addEventListener("click",()=>{stop();state.current=0;updateMetrics();});
  copyButton.addEventListener("click",async()=>{try{await navigator.clipboard.writeText(state.values.map(fmt).join("\n"));copyButton.textContent="Copied ✓";setTimeout(()=>copyButton.textContent="Copy sequence ↗",1400);}catch{setMessage("Clipboard access is unavailable in this browser.",true);}});


  const evidenceLabels={lean_verified:"Lean-verified",cited_conditional:"Cited input",paper_input:"Paper input",paper_proof:"Paper proof",finite_computation:"Finite computation",heuristic:"Heuristic",open:"Open"};
  const claimFilters={lean:["lean_verified"],conditional:["cited_conditional","paper_input"],finite:["finite_computation"],paper:["paper_proof","paper_input"],open:["open"]};
  function renderClaims(snapshot){
    const target=$("claim-ledger"),filter=$("claim-filter").value,claims=snapshot.claims;
    const visible=claims.filter(c=>filter==="all"||(claimFilters[filter]||[]).some(tag=>c.evidence.includes(tag)));
    $("claim-count").textContent=visible.length+" of "+claims.length+" claims";
    target.replaceChildren();
    if(!visible.length){const p=document.createElement("p");p.className="claim-empty";p.textContent="No claims in this evidence category.";target.append(p);return;}
    visible.forEach(claim=>{
      const card=document.createElement("article");card.className="claim-card"+(claim.category==="open"?" open-claim":"");
      const badge=document.createElement("span");badge.className="claim-status";badge.textContent=claim.status_label;card.append(badge);
      const title=document.createElement("h3");title.textContent=claim.title;card.append(title);
      const summary=document.createElement("p");summary.textContent=claim.summary;card.append(summary);
      const tags=document.createElement("div");tags.className="claim-evidence";claim.evidence.forEach(tag=>{const chip=document.createElement("span");chip.textContent=evidenceLabels[tag]||tag;tags.append(chip);});card.append(tags);
      const details=document.createElement("details"),toggle=document.createElement("summary");toggle.textContent="Assumptions & limitations";details.append(toggle);
      const list=document.createElement("ul");claim.caveats.forEach(note=>{const li=document.createElement("li");li.textContent=note;list.append(li);});details.append(list);
      const links=document.createElement("div");links.className="claim-links";claim.artifacts.forEach(item=>{const a=document.createElement("a");a.href="https://github.com/mishaelkeidar/collatz-lab/blob/main/"+item.path;a.target="_blank";a.rel="noreferrer";a.textContent=item.label+" ↗";links.append(a);});details.append(links);card.append(details);target.append(card);
    });
    $("claim-source-meta").textContent="Snapshot reviewed "+snapshot.source.last_reviewed+" · source "+snapshot.source.file+" @ "+snapshot.source.commit.slice(0,7);
  }
  let claimSnapshot=null;
  async function loadClaims(){
    try{const response=await fetch("./data/claims.json",{cache:"no-store"});if(!response.ok)throw new Error("HTTP "+response.status);
      const snapshot=await response.json();if(snapshot.schema_version!=="1.0.0"||!Array.isArray(snapshot.claims))throw new Error("Unsupported schema");
      claimSnapshot=snapshot;renderClaims(snapshot);
    }catch(error){const target=$("claim-ledger");target.replaceChildren();const p=document.createElement("p");p.className="claim-empty";p.textContent="Claim snapshot unavailable. Please consult canonical STATUS.md.";target.append(p);$("claim-count").textContent="Snapshot unavailable";$("claim-source-meta").textContent="Canonical STATUS.md remains authoritative.";}
  }
  $("claim-filter").addEventListener("change",()=>{if(claimSnapshot)renderClaims(claimSnapshot);});

  run();
  loadClaims();
})();