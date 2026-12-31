(() => {
  const $ = (id) => document.getElementById(id);
  const input = $("start-number"), runButton = $("run-button"), limitInput = $("step-limit");
  const playButton = $("play-button"), stepButton = $("step-button"), resetButton = $("reset-button"), copyButton = $("copy-button");
  const chart = $("trajectory-chart"), scene = $("spatial-canvas");
  const state = { values: [], current: 0, timer: null, drag: false, lastX: 0, rotation: 0, zoom: 1, selected: -1 };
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
  function drawScene(){
    const ctx=scene.getContext("2d"),w=scene.width=Math.max(300,scene.clientWidth*devicePixelRatio),h=scene.height=Math.max(260,scene.clientHeight*devicePixelRatio);
    ctx.clearRect(0,0,w,h);const vals=state.values;if(!vals.length)return;
    const count=Math.min(vals.length,180),logs=vals.slice(0,count).map(logMagnitude);
    const max=Math.max(...logs,1),cx=w/2,cy=h/2,scale=Math.min(w,h)*.34*state.zoom;
    const pts=logs.map((v,i)=>{const a=i*.19+state.rotation,r=scale*(.22+.72*(v/max));return{x:cx+Math.cos(a)*r,y:cy+Math.sin(a)*r*.58,z:i};});
    ctx.strokeStyle="#62d8f455";ctx.lineWidth=1.5*devicePixelRatio;ctx.beginPath();pts.forEach((p,i)=>i?ctx.lineTo(p.x,p.y):ctx.moveTo(p.x,p.y));ctx.stroke();
    pts.forEach((p,i)=>{ctx.beginPath();ctx.arc(p.x,p.y,(i===state.selected?5:2.2)*devicePixelRatio,0,Math.PI*2);ctx.fillStyle=i===state.selected?"#a78bfa":"#62d8f4";ctx.shadowColor=ctx.fillStyle;ctx.shadowBlur=(i===state.selected?14:5)*devicePixelRatio;ctx.fill();ctx.shadowBlur=0;});
  }
  function stop(){if(state.timer){clearInterval(state.timer);state.timer=null;}playButton.textContent="▶ Play";}
  function advance(){if(state.current<state.values.length-1){state.current++;updateMetrics();}else stop();}
  function run(){
    stop();const raw=input.value.trim();
    if(!/^\d+$/.test(raw)||raw.length>maxDigits||BigInt(raw)<1n){setMessage("Enter a positive integer with up to 100 digits.",true);return;}
    const result=calculate(BigInt(raw),Number(limitInput.value));state.values=result.values;state.current=0;state.selected=0;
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
  scene.addEventListener("pointerdown",e=>{state.drag=true;state.lastX=e.clientX;scene.setPointerCapture(e.pointerId);});
  scene.addEventListener("pointermove",e=>{if(state.drag){state.rotation+=(e.clientX-state.lastX)*.008;state.lastX=e.clientX;drawScene();}});
  scene.addEventListener("pointerup",e=>{state.drag=false;const rect=scene.getBoundingClientRect(),x=(e.clientX-rect.left)*devicePixelRatio,y=(e.clientY-rect.top)*devicePixelRatio;let best=-1,dist=Infinity;const count=Math.min(state.values.length,180),logs=state.values.slice(0,count).map(logMagnitude),max=Math.max(...logs,1),w=scene.width,h=scene.height,cx=w/2,cy=h/2,scale=Math.min(w,h)*.34*state.zoom;logs.forEach((v,i)=>{const a=i*.19+state.rotation,r=scale*(.22+.72*(v/max)),d=Math.hypot(cx+Math.cos(a)*r-x,cy+Math.sin(a)*r*.58-y);if(d<dist){dist=d;best=i;}});if(best>=0&&dist<35*devicePixelRatio){state.selected=best;$("point-detail").textContent="Iteration "+best+" · value "+fmt(state.values[best]);drawScene();}});
  scene.addEventListener("pointercancel",()=>{state.drag=false;});
  scene.addEventListener("lostpointercapture",()=>{state.drag=false;});
  scene.addEventListener("wheel",e=>{e.preventDefault();state.zoom=Math.max(.55,Math.min(1.8,state.zoom*(e.deltaY<0?1.08:.92)));drawScene();},{passive:false});
  window.addEventListener("resize",()=>{drawChart();drawScene();});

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