(() => {
"use strict";
const canvas=document.getElementById("spatial-canvas"),fallback=document.getElementById("spatial-fallback");
const mode=document.getElementById("spatial-mode"),slider=document.getElementById("scene-point"),output=document.getElementById("scene-point-value");
const detail=document.getElementById("point-detail"),status=document.getElementById("scene-status"),reset=document.getElementById("scene-reset");
if(!canvas||!fallback||!mode||!slider||!output||!detail||!status)return;
const S={values:[],points:[],selected:0,yaw:.62,pitch:.34,distance:3.5,drag:false,moved:false,x:0,y:0,callback:null,gl:null,program:null,buffer:null,view:"3d",dpr:1};
const VSH="attribute vec3 p;attribute vec3 c;attribute float s;uniform mat4 m;uniform float d;varying vec3 color;void main(){gl_Position=m*vec4(p,1.0);gl_PointSize=s*d;color=c;}";
const FSH="precision mediump float;uniform float roundPoint;varying vec3 color;void main(){if(roundPoint>.5){vec2 q=gl_PointCoord-vec2(.5);if(dot(q,q)>.25)discard;}gl_FragColor=vec4(color,1.0);}";
function say(t){status.textContent=t;}
function shader(gl,type,source){const sh=gl.createShader(type);gl.shaderSource(sh,source);gl.compileShader(sh);if(!gl.getShaderParameter(sh,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(sh));return sh;}
function init(){
 try{
  const gl=canvas.getContext("webgl",{antialias:true,alpha:true,powerPreference:"low-power"});if(!gl)throw Error("WebGL unavailable");
  const a=shader(gl,gl.VERTEX_SHADER,VSH),b=shader(gl,gl.FRAGMENT_SHADER,FSH),p=gl.createProgram();
  gl.attachShader(p,a);gl.attachShader(p,b);gl.linkProgram(p);gl.deleteShader(a);gl.deleteShader(b);
  if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(p));
  S.gl=gl;S.program=p;S.buffer=gl.createBuffer();gl.enable(gl.DEPTH_TEST);gl.enable(gl.BLEND);gl.blendFunc(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA);
  gl.clearColor(.025,.055,.105,0);
  canvas.addEventListener("webglcontextlost",e=>{e.preventDefault();S.gl=null;mode.value="2d";mode.querySelector('option[value="3d"]').disabled=true;setMode("2d");say("WebGL context lost; the 2D view is active.");});
  say("3D scene ready. Drag to orbit; use the slider or keyboard to inspect points.");return true;
 }catch(e){mode.querySelector('option[value="3d"]').disabled=true;mode.value="2d";say("WebGL unavailable; the accessible 2D view is active.");return false;}
}
function mul(a,b){const o=new Float32Array(16);for(let c=0;c<4;c++)for(let r=0;r<4;r++)o[c*4+r]=a[r]*b[c*4]+a[4+r]*b[c*4+1]+a[8+r]*b[c*4+2]+a[12+r]*b[c*4+3];return o;}
function perspective(f,aspect,n,far){const t=1/Math.tan(f/2),q=1/(n-far);return new Float32Array([t/aspect,0,0,0,0,t,0,0,0,0,(far+n)*q,-1,0,0,2*far*n*q,0]);}
function look(eye){let z=eye.map((v,i)=>v),len=Math.hypot(...z);z=z.map(v=>v/len);let x=[z[2],0,-z[0]],xl=Math.hypot(...x)||1;x=x.map(v=>v/xl);const y=[z[1]*x[2]-z[2]*x[1],z[2]*x[0]-z[0]*x[2],z[0]*x[1]-z[1]*x[0]];return new Float32Array([x[0],y[0],z[0],0,x[1],y[1],z[1],0,x[2],y[2],z[2],0,-x[0]*eye[0]-x[1]*eye[1]-x[2]*eye[2],-y[0]*eye[0]-y[1]*eye[1]-y[2]*eye[2],-z[0]*eye[0]-z[1]*eye[1]-z[2]*eye[2],1]);}
function mvp(){const cp=Math.cos(S.pitch),eye=[S.distance*cp*Math.sin(S.yaw),S.distance*Math.sin(S.pitch),S.distance*cp*Math.cos(S.yaw)];return mul(perspective(Math.PI/4,canvas.width/Math.max(1,canvas.height),.1,30),look(eye));}
function build(values){const count=Math.min(values.length,1800),a=[];for(let i=0;i<count;i++){const index=count===values.length?i:Math.round(i*(values.length-1)/Math.max(1,count-1)),v=values[index],s=v.toString(),log=Math.log10(Number(s.slice(0,14)))+Math.max(0,s.length-14);a.push({index,value:v,log,even:v%2n===0n});}const lo=Math.min(...a.map(p=>p.log)),hi=Math.max(...a.map(p=>p.log)),range=Math.max(1e-9,hi-lo);return a.map(p=>({index:p.index,value:p.value,x:values.length<2?0:2*p.index/(values.length-1)-1,y:2*(p.log-lo)/range-1,z:p.even?-.34:.34,even:p.even}));}
function project(p,m){const x=p.x,y=p.y,z=p.z,cx=m[0]*x+m[4]*y+m[8]*z+m[12],cy=m[1]*x+m[5]*y+m[9]*z+m[13],w=m[3]*x+m[7]*y+m[11]*z+m[15];if(w<=0)return null;return{x:(cx/w*.5+.5)*canvas.clientWidth,y:(1-(cy/w*.5+.5))*canvas.clientHeight};}
function draw3(){const gl=S.gl;if(!gl||S.view!=="3d")return;const w=Math.max(1,Math.floor(canvas.clientWidth*S.dpr)),h=Math.max(1,Math.floor(canvas.clientHeight*S.dpr));if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;}gl.viewport(0,0,w,h);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);if(!S.points.length)return;
 const a=[];function push(p,c,size){a.push(p.x,p.y,p.z,c[0],c[1],c[2],size);}
 const axis=[[-1.12,0,0,1.12,0,0],[0,-1.12,0,0,1.12,0],[0,0,-.58,0,0,.58]];
 axis.forEach(v=>{push({x:v[0],y:v[1],z:v[2]},[.24,.38,.56],1);push({x:v[3],y:v[4],z:v[5]},[.24,.38,.56],1);});
 const picked=S.points.reduce((best,p)=>Math.abs(p.index-S.selected)<Math.abs(best.index-S.selected)?p:best,S.points[0]);
 S.points.forEach(p=>push(p,p.index===picked.index?[1,.78,.36]:p.even?[.35,.84,.96]:[.67,.56,.98],p.index===picked.index?13:6));
 gl.useProgram(S.program);gl.bindBuffer(gl.ARRAY_BUFFER,S.buffer);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array(a),gl.DYNAMIC_DRAW);
 const stride=28,loc=(n)=>gl.getAttribLocation(S.program,n);gl.enableVertexAttribArray(loc("p"));gl.vertexAttribPointer(loc("p"),3,gl.FLOAT,false,stride,0);gl.enableVertexAttribArray(loc("c"));gl.vertexAttribPointer(loc("c"),3,gl.FLOAT,false,stride,12);gl.enableVertexAttribArray(loc("s"));gl.vertexAttribPointer(loc("s"),1,gl.FLOAT,false,stride,24);
 gl.uniformMatrix4fv(gl.getUniformLocation(S.program,"m"),false,mvp());gl.uniform1f(gl.getUniformLocation(S.program,"d"),S.dpr);gl.uniform1f(gl.getUniformLocation(S.program,"roundPoint"),0);gl.drawArrays(gl.LINES,0,6);gl.drawArrays(gl.LINE_STRIP,6,S.points.length);gl.uniform1f(gl.getUniformLocation(S.program,"roundPoint"),1);gl.drawArrays(gl.POINTS,6,S.points.length);
}
function draw2(){if(S.view!=="2d")return;const ctx=fallback.getContext("2d"),w=Math.max(1,Math.floor(fallback.clientWidth*S.dpr)),h=Math.max(1,Math.floor(fallback.clientHeight*S.dpr));if(fallback.width!==w||fallback.height!==h){fallback.width=w;fallback.height=h;}ctx.clearRect(0,0,w,h);ctx.strokeStyle="#263b5b";ctx.lineWidth=S.dpr;for(let i=0;i<5;i++){const y=24*S.dpr+(h-48*S.dpr)*i/4;ctx.beginPath();ctx.moveTo(24*S.dpr,y);ctx.lineTo(w-24*S.dpr,y);ctx.stroke();}if(!S.points.length)return;const pad=28*S.dpr,pw=w-2*pad,ph=h-2*pad,picked=S.points.reduce((best,p)=>Math.abs(p.index-S.selected)<Math.abs(best.index-S.selected)?p:best,S.points[0]);ctx.beginPath();S.points.forEach((p,i)=>{const x=pad+p.index/Math.max(1,S.values.length-1)*pw,y=pad+(1-(p.y+1)/2)*ph;i?ctx.lineTo(x,y):ctx.moveTo(x,y);});ctx.strokeStyle="#62d8f4";ctx.lineWidth=2*S.dpr;ctx.stroke();S.points.forEach(p=>{const x=pad+p.index/Math.max(1,S.values.length-1)*pw,y=pad+(1-(p.y+1)/2)*ph;ctx.beginPath();ctx.arc(x,y,p.index===picked.index?5*S.dpr:2.4*S.dpr,0,Math.PI*2);ctx.fillStyle=p.index===picked.index?"#ffc76b":p.even?"#62d8f4":"#a78bfa";ctx.fill();});ctx.fillStyle="#8296b5";ctx.font=(10*S.dpr)+"px monospace";ctx.fillText("ITERATION →",pad,h-8*S.dpr);ctx.fillText("LOG VALUE ↑",pad,14*S.dpr);}
function redraw(){draw3();draw2();}
function select(i,notify){if(!S.values.length)return;S.selected=Math.max(0,Math.min(S.values.length-1,Number(i)||0));const v=S.values[S.selected];detail.textContent="Iteration "+S.selected+" · value "+v.toString()+" · "+(v%2n===0n?"even → n / 2":"odd → 3n + 1");output.textContent=String(S.selected);slider.value=String(S.selected);canvas.setAttribute("aria-label","3D Collatz trajectory; selected iteration "+S.selected+", value "+v.toString());fallback.setAttribute("aria-label","2D Collatz trajectory; selected iteration "+S.selected+", value "+v.toString());redraw();if(notify&&S.callback)S.callback(S.selected);}
function setMode(v){S.view=v==="2d"?"2d":"3d";const use3=S.view==="3d"&&!!S.gl;canvas.hidden=!use3;fallback.hidden=use3;if(!use3)S.view="2d";redraw();}
function resize(){S.dpr=Math.min(2,window.devicePixelRatio||1);redraw();}
function resetCamera(){S.yaw=.62;S.pitch=.34;S.distance=3.5;redraw();}
function nearest(x,y){const m=mvp(),r=canvas.getBoundingClientRect();let best=-1,dist=Infinity;S.points.forEach(p=>{const q=project(p,m);if(!q)return;const d=Math.hypot(q.x-(x-r.left),q.y-(y-r.top));if(d<dist){dist=d;best=p.index;}});return dist<30?best:-1;}
let hasWebGL=false,initialized=false;
function initialize(){if(initialized)return;initialized=true;hasWebGL=init();if(!hasWebGL){mode.value="2d";mode.querySelector('option[value="3d"]').disabled=true;}else if(mode.value!=="2d"){mode.value="3d";}setMode(mode.value);resize();}
mode.addEventListener("change",()=>{if(mode.value==="3d"&&!initialized)initialize();setMode(mode.value);});slider.addEventListener("input",()=>select(slider.value,true));reset.addEventListener("click",resetCamera);
canvas.addEventListener("pointerdown",e=>{S.drag=true;S.moved=false;S.x=e.clientX;S.y=e.clientY;canvas.setPointerCapture(e.pointerId);});
canvas.addEventListener("pointermove",e=>{if(!S.drag)return;const dx=e.clientX-S.x,dy=e.clientY-S.y;if(Math.abs(dx)+Math.abs(dy)>2)S.moved=true;if(S.moved){S.yaw+=dx*.008;S.pitch=Math.max(-1.35,Math.min(1.35,S.pitch+dy*.006));redraw();}S.x=e.clientX;S.y=e.clientY;});
canvas.addEventListener("pointerup",e=>{S.drag=false;if(!S.moved){const i=nearest(e.clientX,e.clientY);if(i>=0)select(i,true);}});canvas.addEventListener("pointercancel",()=>S.drag=false);canvas.addEventListener("lostpointercapture",()=>S.drag=false);
canvas.addEventListener("wheel",e=>{e.preventDefault();S.distance=Math.max(1.8,Math.min(8,S.distance*(e.deltaY<0?.92:1.08)));redraw();},{passive:false});
canvas.addEventListener("keydown",e=>{if(e.key==="ArrowLeft"||e.key==="ArrowRight"){S.yaw+=(e.key==="ArrowLeft"?-1:1)*.12;e.preventDefault();redraw();}else if(e.key==="ArrowUp"||e.key==="ArrowDown"){S.pitch=Math.max(-1.35,Math.min(1.35,S.pitch+(e.key==="ArrowUp"?1:-1)*.1));e.preventDefault();redraw();}else if(e.key==="+"||e.key==="="||e.key==="-"){S.distance=Math.max(1.8,Math.min(8,S.distance*(e.key==="-"?1.1:.9)));e.preventDefault();redraw();}else if(e.key==="Home"){resetCamera();e.preventDefault();}else if(e.key==="PageDown"||e.key==="PageUp"){select(S.selected+(e.key==="PageDown"?1:-1),true);e.preventDefault();}});
if(window.ResizeObserver){new ResizeObserver(resize).observe(canvas.parentElement);new ResizeObserver(resize).observe(fallback.parentElement);}else window.addEventListener("resize",resize);
mode.value="2d";setMode("2d");resize();
if("IntersectionObserver" in window){const observer=new IntersectionObserver(entries=>{if(entries.some(entry=>entry.isIntersecting)){initialize();observer.disconnect();}},{rootMargin:"300px 0px"});observer.observe(canvas.parentElement);}else{initialize();}
window.CollatzSpatial={setTrajectory(values,onSelect){S.values=Array.isArray(values)?values.slice():[];S.points=build(S.values);S.callback=typeof onSelect==="function"?onSelect:null;slider.max=String(Math.max(0,S.values.length-1));slider.disabled=!S.values.length;select(0,false);say(S.values.length+" exact trajectory values loaded. Coordinates are for display, not a mathematical embedding.");},setProgress(i){if(S.values.length)select(i,false);}};
})();