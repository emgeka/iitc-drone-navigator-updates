// ==UserScript==
// @id           drone-navigator@emgeka
// @name         IITC plugin: Drone Navigator (Beta)
// @namespace    https://github.com/emgeka/iitc-drone-navigator
// @version      0.1.0.19
// @updateURL    https://raw.githubusercontent.com/emgeka/iitc-drone-navigator-updates/main/drone-navigator.user.js
// @downloadURL  https://raw.githubusercontent.com/emgeka/iitc-drone-navigator-updates/main/drone-navigator.user.js
// @description  Drone Navigator 0.1.0-beta.19 – Drohnenrouten planen und Sprünge dokumentieren
// @author       emgeka
// @category     Layer
// @match        https://intel.ingress.com/*
// @grant        none
// ==/UserScript==

function droneNavigator(info) {
  'use strict';
  const R = 6371000, rad = Math.PI / 180;
  const dot = (a,b) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const minus = (a,b) => a.map((v,k)=>v-b[k]);
  const norm = a => Math.hypot(...a);
  const unit = a => a.map(x=>x/norm(a));
  const dist = (a,b) => 2*R*Math.asin(Math.min(1,norm(minus(a.v,b.v))/2));
  // WGS84 Earth-centered coordinates. Correct short chords to arcs.
  // At 1250 m the chord correction itself is only about 2 micrometres.
  const STANDARD_HOP=1250, MAX_HOP=1500;
  function wgs84(a,b) {
    const chord=norm(minus(a.xyz,b.xyz));
    return chord<10000 ? chord+chord**3/(24*R*R) : dist(a,b);
  }
  function point(id,name,lat,lng) {
    const p=lat*rad, l=lng*rad;
    const v=[Math.cos(p)*Math.cos(l),Math.cos(p)*Math.sin(l),Math.sin(p)];
    const e2=0.0066943799901413165, n=6378137/Math.sqrt(1-e2*v[2]**2);
    return {id,name,lat,lng,v,xyz:[n*v[0],n*v[1],n*(1-e2)*v[2]]};
  }
  // S2 quadratic projection. Axis swaps and reflections preserve the cell grid.
  function cell(v) {
    const k=v.map(Math.abs).indexOf(Math.max(...v.map(Math.abs)));
    const u=(k+1)%3, w=(k+2)%3, n=65536;
    function edges(i) {
      const t=v[i]/Math.abs(v[k]);
      const s=t>=0 ? Math.sqrt(1+3*t)/2 : 1-Math.sqrt(1-3*t)/2;
      const j=Math.min(n-1,Math.max(0,Math.floor(s*n)));
      return [j/n,(j+1)/n].map(x=>x>=.5?(4*x*x-1)/3:(1-4*(1-x)**2)/3);
    }
    const a=edges(u), b=edges(w);
    return [[0,0],[1,0],[1,1],[0,1]].map(([i,j])=>{
      const c=[]; c[k]=Math.sign(v[k]); c[u]=a[i]; c[w]=b[j]; return unit(c);
    });
  }
  function regular(a,b,radius) {
    const d=dist(a,b);
    if(d<=radius) return true;
    // L16 cells are smaller than 400 m across. Radius is at least 400 m.
    if(d>radius+400) return false;
    const c=b.corners || (b.corners=cell(b.v));
    return touches(a,c,radius);
  }
  // Walk the L16 grid across shared edges, including cells with no loaded portals.
  function coverage(a,radius) {
    if(!(radius>=400 && radius<=700)) return [];
    const queue=[cell(a.v)], seen=new Set(), rings=[];
    for(let n=0;n<queue.length;n++) {
      const c=queue[n], center=unit(c[0].map((_,j)=>c.reduce((sum,p)=>sum+p[j],0)));
      const key=center.map(x=>x.toFixed(10)).join(',');
      if(seen.has(key)) continue;
      seen.add(key);
      if(n && !touches(a,c,radius)) continue;
      rings.push(c.map(([x,y,z])=>[Math.atan2(z,Math.hypot(x,y))/rad,
        a.lng+((Math.atan2(y,x)/rad-a.lng+540)%360)-180]));
      for(let i=0;i<4;i++) {
        const mid=unit(c[i].map((v,j)=>v+c[(i+1)%4][j]));
        queue.push(cell(unit(mid.map((x,j)=>x+(x-center[j])*.01))));
      }
    }
    return rings;
  }
  function touches(a,c,radius) {
    return c.some((p,i)=>{
      const edge=minus(c[(i+1)%4],p);
      const t=Math.max(0,Math.min(1,dot(minus(a.v,p),edge)/dot(edge,edge)));
      const closest=unit(p.map((x,j)=>x+t*edge[j]));
      return norm(minus(a.v,closest))<=2*Math.sin(radius/(2*R));
    });
  }
  function bearing(a,b) {
    const dl=(b.lng-a.lng)*rad, p=a.lat*rad, q=b.lat*rad;
    return Math.atan2(Math.sin(dl)*Math.cos(q),Math.cos(p)*Math.sin(q)-
      Math.sin(p)*Math.cos(q)*Math.cos(dl))/rad;
  }
  const pair=(a,b)=>a.id+'>'+b.id;
  // Positive hop costs imply a simple optimal path: each destination key counts once.
  async function route(points,start,end,opt,skip,cancel=()=>false) {
    const mode=opt.profile||(opt.long?'theory':'regular');
    const limit=Math.min(MAX_HOP,opt.limit??STANDARD_HOP);
    const size=mode==='regular'?opt.radius+400:Math.max(limit,opt.radius+400);
    const bin=p=>p.v.map(x=>Math.floor(x*R/size));
    const grid=new Map(),best=new Map(),heap=[];
    for(const p of points){
      const k=bin(p).join();
      if(!grid.has(k)) grid.set(k,new Set());
      grid.get(k).add(p);
    }
    function compare(a,b){
      // Assisted changes which destinations are allowed. The profile keeps its priority.
      if(mode==='safe') return a.missing-b.missing || a.longs-b.longs || a.hops-b.hops;
      return a.hops-b.hops || a.missing-b.missing || a.longs-b.longs;
    }
    function push(node){
      best.set(node.p,node);
      let i=heap.length;
      while(i>0){
        const parent=(i-1)>>1;
        if(compare(heap[parent],node)<=0) break;
        heap[i]=heap[parent];i=parent;
      }
      heap[i]=node;
    }
    function pop(){
      const root=heap[0],tail=heap.pop();
      if(heap.length){
        let i=0;
        while(2*i+1<heap.length){
          let child=2*i+1;
          if(child+1<heap.length && compare(heap[child+1],heap[child])<0) child++;
          if(compare(heap[child],tail)>=0) break;
          heap[i]=heap[child];i=child;
        }
        heap[i]=tail;
      }
      return root;
    }
    push({p:start,hops:0,longs:0,missing:0});
    let count=0,deadline=performance.now()+12;
    while(heap.length){
      const current=pop(),a=current.p;
      if(best.get(a)!==current) continue;
      if(a===end){
        const path=[];
        for(let node=current;node;node=node.prev) path.push(node.p);
        return path.reverse();
      }
      const [x,y,z]=bin(a);
      grid.get([x,y,z].join())?.delete(a);
      for(let j=x-1;j<=x+1;j++) for(let k=y-1;k<=y+1;k++) for(let l=z-1;l<=z+1;l++){
        const bucket=grid.get([j,k,l].join());
        if(!bucket) continue;
        for(const b of bucket){
          if(++count%256===0 && performance.now()>deadline){
            await new Promise(resolve=>setTimeout(resolve,0));
            if(cancel()) return [];
            deadline=performance.now()+12;
          }
          const old=best.get(b);
          if(old && old.missing<=current.missing && old.longs<=current.longs && old.hops<=current.hops+1) continue;
          const meters=dist(a,b);
          if(meters>size || meters>MAX_HOP || skip.has(pair(a,b))) continue;
          const long=!regular(a,b,opt.radius);
          if(long && (mode==='regular'||meters>limit)) continue;
          const missing=long && mode!=='theory' && !opt.keys?.has(b.id);
          if(missing && (!opt.assisted||opt.blocked?.has(b.id))) continue;
          const node={p:b,prev:current,hops:current.hops+1,longs:current.longs+Number(long),missing:current.missing+Number(missing)};
          if(!old||compare(node,old)<0) push(node);
        }
      }
    }
    return [];
  }
  // Sync may replace the entire registered field. Keep the durable log separate.
  function syncJournal(owner,name,field,records,accept,changed,status) {
    let enabled=false,registered=false,ready=false,busy=false;
    const sync=()=>window.plugin.sync;
    function reconcile(read=false) {
      if(!enabled || !ready || busy) return;
      busy=true;
      try {
        const s=sync();
        if(s.isInitialized && !s.isInitialized(name,field)) return status('Warte auf IITC Sync …');
        const remote=(read && s.getFileMap?.(name,field)) || owner[field];
        let added=false;
        for(const [id,row] of Object.entries(remote)) {
          if(!Object.hasOwn(records,id) && accept(id,row)) {records[id]=row;added=true;}
        }
        if(added) changed();
        const keys=Object.keys(records).filter(id=>!Object.hasOwn(remote,id));
        owner[field]={...remote,...records};
        if(keys.length) s.updateMap(name,field,keys);
        status(keys.length?'An IITC Sync übergeben · '+keys.length:'Zuletzt eingelesen · '+new Date().toLocaleTimeString('de-DE'));
      } catch { status('Sync unterbrochen · lokal weiterarbeiten'); }
      finally {busy=false;}
    }
    function connect() {
      if(!enabled || registered) return;
      const s=sync();
      if(!s?.registerMapForSync || !s.updateMap) return status('IITC Sync fehlt · nur lokal');
      owner[field]={};
      registered=true;
      status('Warte auf IITC Sync · ggf. dort anmelden');
      try {
        s.registerMapForSync(name,field,()=>reconcile(true),()=>{if(!ready){ready=true;reconcile(true);}});
      } catch {registered=false;status('Sync nicht bereit · IITC neu laden');}
    }
    return {connect,push:()=>reconcile(),set(value){
      enabled=value;
      if(!enabled) status(registered?'Pausiert · zum vollständigen Trennen IITC neu laden':'Nur lokal');
      else if(ready) reconcile(true);
      else connect();
    }};
  }
  const api={point,dist,wgs84,regular,bearing,route,coverage};
  if(typeof window==='undefined') return api;
  if(typeof window.plugin!=='function') window.plugin=Object.assign(function(){},window.plugin);
  const currentVersion='0.1.0.19';
  if(window.plugin.droneNavigator) {
    // Older builds register the same namespace. Never start a second layer or write to its storage.
    if(!window.__dnDuplicateNotice){
      window.__dnDuplicateNotice=true;
      window.alert?.('Drone Navigator wurde mehrfach geladen. Eine andere Kopie ist bereits aktiv. Bitte in IITC unter Plugins nur eine Kopie aktivieren und IITC neu laden. Diese Kopie wurde übersprungen: '+(info?.fileName||currentVersion));
    }
    return;
  }
  api.version=currentVersion;
  window.plugin.droneNavigator=api;
  function setup() {
    const L=window.L, map=window.map, layer=L.layerGroup();
    const cache=new Map(), skip=new Set(), storage='emgeka.droneNavigator.v1';
    let selected,start,end,path=[],run=0,active=false,log=[],message='',armed='';
    const box=document.createElement('section');
    box.id='dn-panel';
    const style=document.createElement('style');
    style.textContent=`
    .leaflet-marker-icon.dn-drone,.leaflet-marker-icon.dn-drone *{pointer-events:none!important;user-select:none}
    .leaflet-marker-icon.dn-drone::after{content:"";position:absolute;top:100%;left:50%;margin-left:-4px;
      border:4px solid transparent;border-top:5px solid #16e2fa;pointer-events:none}
    #dn-panel{position:absolute;display:flex;flex-direction:column;box-sizing:border-box;z-index:990;
      font:13px/1.4 system-ui,sans-serif;color:#e3f5fc;background:#091828f5;border:1px solid #296079;
      box-shadow:0 6px 24px #0007;border-radius:12px;overflow:hidden;text-align:left}
    #dn-panel *{box-sizing:border-box;font:inherit;color:inherit;overflow-wrap:anywhere}
    #dn-panel .dn-head,#dn-panel .row{display:flex;align-items:center;gap:6px}
    #dn-panel .dn-head{touch-action:none;user-select:none;cursor:grab;flex:none;padding:7px 10px;background:#10293d;color:#62e8f4;font-weight:700}
    #dn-panel .dn-head small{font-size:11px;color:#afd1dd;margin-left:auto}
    #dn-panel .body{padding:10px;overflow:auto;min-height:0;overscroll-behavior:contain;touch-action:pan-y} #dn-panel .row{margin:6px 0}
    #dn-panel button,#dn-panel select,#dn-panel input[type=number]{background:#153348;border:1px solid #336079;
      border-radius:6px;padding:6px;min-height:34px;cursor:pointer;min-width:0}
    #dn-panel button{flex:1} #dn-panel button:hover{border-color:#5ce8ff}
    #dn-panel .dn-head.moving{cursor:grabbing} #dn-panel .dn-head button{flex:none;width:34px;touch-action:manipulation} #dn-panel button:disabled{opacity:.5}
    #dn-panel #dn-progress{padding:5px 10px;flex:none}
    #dn-panel #dn-scan,#dn-panel #dn-continue{flex:none;margin:3px 8px}
    #dn-panel #dn-scan{background:#562630;border-color:#bc6374;color:#fff}
    #dn-panel .primary{background:#60e5e6;color:#052130;font-weight:650}
    #dn-panel .note{color:#abd0dc;font-size:12px} #dn-panel .warn{color:#ffc476}
    #dn-panel summary{cursor:pointer;padding:6px 0;color:#7fe8fa}
    #dn-panel [hidden]{display:none} #dn-panel input[type=number]{width:75px}
    #dn-panel #dn-steps button{display:block;width:100%;margin:4px 0;text-align:left}
    #dn-panel .dn-need{margin:6px 0;padding:4px 0;border-top:1px solid #296079}
    #dn-panel .dn-need button{margin:2px 3px 2px 0}
    #dn-panel .dn-need>button:first-child{width:100%;text-align:left}
    #dn-panel .key-actions{display:flex;gap:5px;margin:5px 0}
    #dn-panel .key-actions button{margin:0;min-height:40px}
    #dn-panel .key-actions button[aria-pressed=true]{color:#052130;background:#60e5e6;font-weight:650}
    #dn-panel .key-actions button:last-child[aria-pressed=true]{background:#ffca7e}
    #dn-panel .dn-avoid{width:100%;font-size:12px}
    #dn-panel #dn-profile{flex:1}
    #dn-panel #dn-Updates{flex:none;padding:3px 8px;min-height:32px;border-color:#296079;color:#7fe8fa}
    #dn-panel #dn-Updates.fresh{color:#092028;background:#60e5e6}
    #dn-panel #dn-Channels{border-bottom:1px solid #296079;padding-bottom:8px;margin-bottom:8px}
    #dn-panel #dn-Channels .active{border-color:#60e5e6;color:#60e5e6}
    #dn-panel #dn-Address{width:100%;background:#10293d}
    #dn-panel .dn-color{display:grid;grid-template-columns:1fr 44px 85px;align-items:center;gap:6px;margin:6px 0}
    #dn-panel .dn-color input{width:100%;min-width:0;height:40px;margin:0;padding:3px;border:1px solid #336079;background:#153348;border-radius:6px}
    #dn-panel .dn-color input[type=text]{font:14px monospace;text-align:center}
    #dn-panel .dn-color input[type=color]{cursor:pointer}
    #dn-panel .body{flex:1 1 auto;padding-bottom:48px}
    #dn-panel .dn-grip{position:absolute;bottom:0;right:0;width:42px;height:42px;touch-action:none;user-select:none;cursor:nwse-resize;
      color:#77ede5;background:linear-gradient(135deg,transparent 30%,#10293d 59%);display:flex;align-items:end;justify-content:end;padding:7px}
    #dn-panel .dn-grip::after{content:"";width:16px;height:16px;background:repeating-linear-gradient(135deg,transparent 0 3px,currentColor 3px 5px);clip-path:polygon(100% 0,100% 100%,0 100%)}
    #dn-panel #dn-west{left:0;right:auto;transform:scaleX(-1);cursor:nesw-resize}
    #dn-panel .dn-grip[hidden]{display:none}
    #dn-panel .dn-grip:focus-visible{outline:2px solid #77ede5;outline-offset:-3px}
    #dn-panel .dn-head button[hidden],#dn-panel .body[hidden],#dn-panel .row[hidden],#dn-panel .dn-head.collapsed ~ #dn-progress,#dn-panel .dn-head.collapsed ~ #dn-continue,#dn-panel .dn-head.collapsed ~ #dn-scan{display:none}
    #dn-panel #dn-when{background:#10293d;color-scheme:dark;max-width:100%;border:1px solid #336079;padding:5px}
    #dn-panel #dn-entry{padding:7px;background:#10293d;border-radius:6px}
    #dn-panel #dn-retract{max-width:100%;width:100%}
    #dn-map-toggle{width:36px;height:36px;border-radius:5px;background:#10293d;color:#62e8f4;border:1px solid #336079;cursor:pointer;font:bold 13px system-ui}
    #dn-map-toggle[aria-pressed=true]{background:#62e8f4;color:#091828}
    @media(max-width:600px){#dn-panel .dn-head{padding:5px 8px} #dn-panel button{min-height:38px}}
    `;
    document.head.append(style);
    box.innerHTML=`<div class="dn-head" title="Zum Verschieben ziehen"><span aria-hidden="true">⠿</span><span style="display:flex;flex-wrap:wrap;align-items:center;gap:0 6px;flex:1;min-width:0">Drone Navigator <small>0.1.0-beta.19</small></span><button id="dn-home" title="Position und Größe zurücksetzen" aria-label="Position und Größe zurücksetzen">↺</button><button id="dn-fold" aria-label="Einklappen" title="Einklappen">−</button><button id="dn-close" title="Schließen" aria-label="Schließen" hidden>×</button></div>
    <div id="dn-progress" class="note" role="status" hidden></div>
    <button id="dn-continue" class="primary" hidden>Weiter prüfen · bis zu 12 Ansichten</button>
    <button id="dn-scan" hidden>Scan stoppen</button>
    <div class="body">
      <button id="dn-Updates" aria-expanded="false" aria-controls="dn-Channels">Updates ▾</button>
      <section id="dn-Channels" hidden aria-label="Update-Kanal">
        <div id="dn-Installed" class="note"></div>
        <div id="dn-Native" hidden>
          <div class="note">IITC Mobile aktualisiert aktivierte Plugins beim Start entsprechend dem Prüfintervall. Bei „Erweiterung aktualisiert“ auf „IITC neuladen“ tippen.</div>
          <details><summary>Jetzt aktualisieren</summary>
            <p>Einstellungen → Erweiterte Einstellungen → Updates für Benutzerplugins → Pluginupdate erzwingen</p>
            <p class="note">Prüft alle aktivierten Benutzerplugins. Für automatische Prüfungen z. B. „1 Tag“ einstellen. Erneutes Hinzufügen per URL oder Datei kann Kopien anlegen.</p>
          </details>
          <div class="note" id="dn-File"></div>
          <div class="note" id="dn-After" role="status"></div>
          <button id="dn-Reload" hidden>IITC neu laden</button>
        </div>
        <div class="row"><button id="dn-Stable">Stable</button><button id="dn-Beta">Beta</button></div>
        <button id="dn-Check">Jetzt nach Updates suchen</button>
        <div id="dn-ChannelStatus" role="status"></div>
        <div id="dn-Install" hidden>
          <div class="row"><a id="dn-Link" target="_blank" rel="noopener noreferrer" style="color:#65e8cf">Skript öffnen ↗</a>
          <button id="dn-CopyLink">URL kopieren</button></div>
          <input readonly hidden id="dn-Address" aria-label="Installationsadresse">
        </div>
        <div class="note">Stable für freigegebene Versionen, Beta zum Testen. Der Kanal wechselt erst mit der Installation in IITC.</div>
      </section>
      <div id="dn-position"></div>
      <div id="dn-pick" class="note"></div>
      <div class="row"><label><input id="dn-visited" type="checkbox"> Besucht</label>
        <span class="note" id="dn-origin"></span><span style="margin-left:auto" id="dn-total"></span></div>
      <div class="row" id="dn-actions" hidden><button id="dn-addvisit">+ Besuch</button><button id="dn-setpos">Als Standort</button></div>
      <div id="dn-entry" hidden>
        <label>Besuchszeit (leer für jetzt)<br><input type="datetime-local" id="dn-when"></label>
        <div><label><input id="dn-move" type="checkbox"> Als aktuellen Standort übernehmen</label></div>
        <div class="row"><button class="primary" id="dn-savevisit">Speichern</button><button id="dn-cancelvisit">Abbrechen</button></div>
        <div id="dn-corrections" hidden><label>Manuellen Besuch zurücknehmen<select id="dn-retract"></select></label>
        <button id="dn-revoke">Ausgewählten Besuch zurücknehmen</button></div>
      </div>
      <div class="note" role="status" id="dn-receipt"></div>
      <div class="row"><button id="dn-start">Als Start</button><button id="dn-end">Als Ziel</button><button id="dn-swap" title="Start und Ziel tauschen">Tauschen</button></div>
      <div id="dn-from"></div><div id="dn-to"></div>
      <div class="row"><label for="dn-profile">Routing</label>
        <select id="dn-profile"><option value="safe">Safe</option><option value="hop">Hoptimized</option><option value="regular">Nur regulär</option><option value="theory">Theoretisch</option></select>
      </div>
      <div id="dn-keyinfo" class="note"></div>
      <div id="dn-assistrow" class="row"><label><input id="dn-assisted" type="checkbox"> Key Assisted · Schlüssel besorgen</label></div>
      <div id="dn-keywarn" class="warn"></div>
      <div class="row"><button id="dn-plan" class="primary">Route planen</button><button id="dn-reset">Route zurücksetzen</button></div>
      <div id="dn-status" role="status"></div>
      <div id="dn-navwarn" class="warn" role="alert"></div>
      <button hidden id="dn-locate">Zur Drohne</button>
      <button hidden id="dn-resume">Vorige Route fortsetzen</button>
      <div id="dn-needs" hidden><div class="warn" id="dn-needtitle"></div></div>
      <button id="dn-regularscan" hidden>Regulären Umweg suchen</button>
      <div id="dn-next" hidden>
        <div id="dn-hint" class="warn"></div>
        <div id="dn-nextkey" hidden></div>
        <details><summary>Flugplan und Rücksprünge</summary><div id="dn-steps"></div></details>
        <div id="dn-sequence"></div><div class="row"><select id="dn-method" aria-label="Methode"><option>Direkt</option><option>ROT</option><option>KV</option><option>RV</option><option>RE</option><option>KDP</option></select>
        <button id="dn-append">+ Schritt</button><button id="dn-undo">Zurücksetzen</button></div>
        <div class="row"><button id="dn-ok" class="primary">Sprung bestätigt</button></div>
        <details><summary>Problem melden und umplanen</summary>
          <div class="row"><select id="dn-result" aria-label="Ergebnis"><option>Nicht sichtbar</option><option>Nicht anwählbar</option><option>Zu weit entfernt</option><option>Sonstiger Abbruch</option></select><button id="dn-fail">Umplanen</button></div>
        </details>
      </div>
      <details id="dn-otherkeys" open hidden><summary id="dn-othersummary">Schlüssel für diese Route</summary>
        <div id="dn-neednote" class="note"></div><div id="dn-needlist"></div>
      </details>
      <button id="dn-comparemode" hidden></button>
      <div id="dn-variant" class="note" role="status"></div>
      <button id="dn-take" hidden>Alternative übernehmen</button>
      <details><summary>Schlüssel und Routing</summary>
        <div class="note">Safe minimiert lange Sprünge. <b style="color:#62e8f4">Hop</b>timized minimiert alle Sprünge. Mit Key Assisted nutzt Safe fehlende Schlüssel nur bei einer Lücke. Hoptimized plant sie auch für Abkürzungen ein. Bei gleich vielen Sprüngen gewinnt der geringere Schlüsselbedarf. Theoretisch ignoriert den Bestand.</div>
        <div class="note">Eigene Angaben gelten lokal. Positive Bestände aus IITC Keys lassen sich im Key Manager ändern. „Nicht vorhanden“ lässt die Route bestehen. Bei Key Assisted kannst du fehlende Schlüssel später besorgen.</div>
        <div id="dn-keywhere" class="note"></div>
        <div id="dn-selectedkey" hidden></div>
        <button id="dn-unblock" hidden>Ausgeschlossene Schlüssel wieder zulassen</button>
      </details>
      <details><summary>Reichweite und Besuche</summary>
        <label><input type="checkbox" id="dn-overlay" checked> Reichweite um die Auswahl</label>
        <div class="note">Türkis zeigt den Radius, die Fläche das S2-Sichtmodell und Rot das Sprunglimit. Die tatsächliche Sichtbarkeit kann abweichen.</div>
        <p class="note">„Gesamt“ zählt verschiedene Portale. Bestätigte Sprünge und „+ Besuch“ zählen je einmal. Unter „+ Besuch“ kannst du manuelle Einträge zurücknehmen. Manuelle und aus Drone Helper übernommene Haken bleiben lokal und belegen keine Anzahl.</p>
        <div id="dn-landings"></div><div class="note" id="dn-dates"></div>
        <button id="dn-geo">Landungen als GeoJSON exportieren</button>
        <p class="note" id="dn-geoInfo" role="status">Enthält Orte, Anzahl sowie erste und letzte Bestätigung.</p>
        <button id="dn-helper">Besuche aus Drone Helper übernehmen</button>
        <div class="note" id="dn-visitInfo" role="status"></div>
      </details>
      <details><summary>Routenfarben</summary>
        <div class="dn-color"><label for="dn-color-regular">Regulär</label><input id="dn-color-regular" type="color">
          <input id="dn-hex-regular" type="text" aria-label="Hex-Farbe Regulär" maxlength="7" autocomplete="off" spellcheck="false"></div>
        <div class="dn-color"><label for="dn-color-long">Lang</label><input id="dn-color-long" type="color">
          <input id="dn-hex-long" type="text" aria-label="Hex-Farbe Lang" maxlength="7" autocomplete="off" spellcheck="false"></div>
        <div class="dn-color"><label for="dn-color-experimental">Experimentell</label><input id="dn-color-experimental" type="color">
          <input id="dn-hex-experimental" type="text" aria-label="Hex-Farbe Experimentell" maxlength="7" autocomplete="off" spellcheck="false"></div>
        <div class="row"><button id="dn-reset-colors">Standardfarben wiederherstellen</button></div>
        <div id="dn-color-note" role="status" class="note">Farbfeld antippen oder Hex-Wert eingeben. Gilt nur für dieses Gerät.</div>
      </details>
      <details><summary>Modell und Diagnose</summary>
        <div class="row">Radius <input aria-label="Radius in Metern" type="number" min="400" max="700" id="dn-radius" value="500"> m · Limit <input aria-label="Limit in Metern" type="number" min="800" max="${MAX_HOP}" id="dn-limit" value="${STANDARD_HOP}"> m</div>
        <div class="note">S2 Level 16 · Modell in Metern. Reguläre Sprünge sind durchgezogen, lange und experimentelle gestrichelt. Über 1.250 m experimentell. Lange Sprünge sind ungewiss. Schlüssel garantieren keine Freigabe. KDP = Zielschlüssel ablegen und wieder aufheben.</div>
        <div id="dn-range"></div><div id="dn-compare"></div>
        <div id="dn-count" class="note"></div><button id="dn-unskip">Ausschlüsse aufheben</button>
        </details>
      <details><summary>Sprungprotokoll und Sync</summary>
        <label><input id="dn-sync" type="checkbox" autocomplete="off"> Über IITC Sync abgleichen</label>
        <div class="note" id="dn-state"></div>
        <div class="note">Standort, Route und Einträge bis Beta 6 bleiben lokal. Sync umfasst auch manuelle Besuche und Rücknahmen. Der Export enthält alle Einträge.</div>
        <div class="row"><button id="dn-copy">JSON kopieren</button><button id="dn-download">JSON speichern</button></div>
        <div id="dn-feedback"></div><textarea hidden readonly id="dn-json" style="width:95%;background:#091828"></textarea>
        <details><summary>JSON wiederherstellen</summary>
          <div class="note">Protokoll ergänzen · Route und vorhandene Einträge bleiben erhalten.</div>
          <input id="dn-file" type="file" accept=".json,application/json,text/plain" aria-label="Protokolldatei" style="width:100%">
          <textarea id="dn-paste" rows="3" placeholder="Oder JSON hier einfügen" aria-label="JSON-Protokoll" style="width:100%;background:#10293d"></textarea>
          <div class="row"><button id="dn-inspect">Prüfen</button><button id="dn-cancel">Abbrechen</button></div>
          <div id="dn-preview" role="status" class="note"></div>
          <div class="row"><button class="primary" id="dn-apply" disabled>Übernehmen</button></div>
        </details>
        <div id="dn-history"></div><button id="dn-clear">Lokales Protokoll löschen</button>
      </details>
    </div>
    <span class="dn-grip" id="dn-west" tabindex="0" role="group" title="Größe ändern" aria-label="Größe links mit Pfeiltasten ändern"></span>
    <span class="dn-grip" id="dn-east" tabindex="0" role="group" title="Größe ändern" aria-label="Größe rechts mit Pfeiltasten ändern"></span>`;
    const el=id=>box.querySelector('#dn-'+id);
    const put=(id,t)=>{el(id).textContent=t};
    const colorKey=storage+'.routeColors';
    const defaults={regular:'#25e7fb',long:'#ffb34e',experimental:'#ff509f'};
    const colors={...defaults};
    const validColor=v=>typeof v==='string' && /^#[0-9a-f]{6}$/i.test(v);
    try {
      const saved=JSON.parse(localStorage.getItem(colorKey)||'{}');
      for(const k of Object.keys(colors)) if(validColor(saved?.[k])) colors[k]=saved[k];
    } catch {put('color-note','Lokale Farben konnten nicht geladen werden.');}
    function paintRoute(save) {
      layer.eachLayer(line=>{
        const k=line.options?.dnRouteType;
        if(k && Object.prototype.hasOwnProperty.call(colors,k)) line.setStyle({color:colors[k]});
      });
      if(!save) return;
      try {
        localStorage.setItem(colorKey,JSON.stringify(colors));
        put('color-note','Auf diesem Gerät gespeichert.');
      } catch {put('color-note','Nur für diese Sitzung geändert.');}
    }
    for(const k of Object.keys(colors)) {
      const picker=el('color-'+k), hex=el('hex-'+k);
      picker.value=hex.value=colors[k];
      function change(source,save) {
        const value=source.value.trim().replace(/^#?/,'#').toLowerCase();
        if(!validColor(value)) {
          if(save) {source.value=colors[k];put('color-note','Bitte sechs Hex-Ziffern eingeben, z. B. #25e7fb.');}
          return;
        }
        colors[k]=picker.value=value;
        if(source!==hex || save) hex.value=value;
        paintRoute(save);
      }
      for(const input of [picker,hex]) {
        input.oninput=()=>change(input,input===hex);
        input.onchange=()=>change(input,true);
      }
    }
    click('reset-colors',()=>{
      for(const k of Object.keys(defaults)) colors[k]=el('color-'+k).value=el('hex-'+k).value=defaults[k];
      paintRoute(true);
    });
    // The installed script determines the channel. Never run source fetched for a version check.
    const checkForUpdates=(()=>{
    const activeChannel='beta',prefix=storage+'.';
    const feed='https://raw.githubusercontent.com/emgeka/iitc-drone-navigator-updates/main/';
    const channels={
      stable:{name:'Stable',url:feed+'stable/drone-navigator.user.js'},
      beta:{name:'Beta',url:feed+'drone-navigator.user.js'}
    };
    const installed=currentVersion;
    const native=typeof window.app?.getVersionCode==='function'||/IITC-Mobile\//i.test(window.navigator?.userAgent||'');
    const lastKey=prefix+'lastRun.'+activeChannel;
    el('Native').hidden=!native;
    if(native){
      put('Check','Version auf GitHub prüfen');
      put('File',info?.fileName?'Aktive Datei · '+info.fileName:'');
      el('Reload').hidden=typeof window.app?.reloadIITC!=='function';
      el('Reload').onclick=()=>{
        if(window.confirm('IITC mit den bereits installierten Dateien neu laden? Eine laufende Routenprüfung wird beendet.')) window.app.reloadIITC(false);
      };
      try {
        const previous=localStorage.getItem(lastKey);
        if(previous && /^\d+(?:\.\d+){2,3}$/.test(previous) && previous!==installed){
          put('After',compareVersions(installed,previous)>0?'Aktualisiert von '+previous+' auf '+installed:
            'Vorher lief '+previous+'. Bitte auf mehrere aktive Kopien prüfen.');
        }
        localStorage.setItem(lastKey,installed);
      } catch {}
    }
    const cacheKey=prefix+'update.'+activeChannel+'.'+installed;
    const versionOK=v=>typeof v==='string' && /^\d{1,8}(?:\.\d{1,8}){2,3}$/.test(v);
    function compareVersions(a,b) {
      const left=a.split('.').map(Number), right=b.split('.').map(Number);
      for(let i=0;i<4;i++) {
        const d=(left[i]||0)-(right[i]||0);
        if(d) return d;
      }
      return 0;
    }
    let cachedUpdate;try {cachedUpdate=JSON.parse(localStorage.getItem(cacheKey)||'null');} catch {}
    let latest=versionOK(cachedUpdate?.version) && Number.isSafeInteger(cachedUpdate.at)?cachedUpdate:null;
    let selectedChannel=activeChannel, checkId=0, controller, running=null, checkFailed=false;
    el('Installed').textContent='Aktiv · '+channels[activeChannel].name+' '+installed;
    function badge() {
      const newer=!checkFailed && latest && compareVersions(latest.version,installed)>0;
      el('Updates').classList.toggle('fresh',!!newer);
      el('Updates').textContent=(newer?'Updates • Neu':'Updates')+(el('Channels').hidden?' ▾':' ▴');
    }
    function cancelCheck() {
      checkId++;
      controller?.abort();
      controller=null;
    }
    function showChannels(show) {
      cancelCheck();
      el('Channels').hidden=!show;
      el('Updates').setAttribute?.('aria-expanded',String(show));
      badge();
      if(show) {  selectChannel(activeChannel); }
    }
    async function fetchVersion(target,request,force) {
      const timer=setTimeout(()=>request.abort(),10000);
      try {
        const url=target.url+(force?'?check='+Date.now():'');
        const response=await fetch(url,{signal:request.signal,credentials:'omit',
          referrerPolicy:'no-referrer',cache:'no-store',redirect:'error'});
        if(response.status===404) return null;
        if(!response.ok) throw Error();
        // Validate metadata only. Never execute the downloaded source.
        const text=await response.text();
        const header=text.match(/^\/\/ ==UserScript==([\s\S]*?)\/\/ ==\/UserScript==/);
        if(!header) throw Error();
        const meta=Object.fromEntries(Array.from(header[1].matchAll(/^\/\/\s*@(\S+)[ \t]+(.+)$/gm),m=>[m[1],m[2].trim()]));
        if(meta.id!=='drone-navigator@emgeka' || meta.updateURL!==target.url ||
           meta.downloadURL!==target.url || !versionOK(meta.version)) throw Error();
        return meta.version;
      } finally { clearTimeout(timer); }
    }
    function installLink(target,label) {
      el('Link').href=el('Address').value=target.url;
      el('Link').textContent=label+' ↗';
      el('Install').hidden=false;
    }
    function showResult() {
      badge();
      if(selectedChannel!==activeChannel) return;
      el('Check').disabled=!!running;
      el('Install').hidden=true;
      const status=el('ChannelStatus');
      if(running) { status.textContent='Prüfe auf GitHub …'; return; }
      if(checkFailed) { status.textContent='Prüfung fehlgeschlagen. Bitte später erneut versuchen.'; return; }
      if(!latest) { status.textContent='Noch keine Prüfung erfolgt.'; return; }
      const cmp=compareVersions(latest.version,installed);
      const time=new Date(latest.at).toLocaleString('de-DE',{dateStyle:'short',timeStyle:'short'});
      status.textContent=(cmp>0?'Neue Version verfügbar':cmp===0?'Du bist auf dem aktuellen Stand':'Installierte Version ist neuer')+
        ' · GitHub '+latest.version+' · Geprüft am '+time;
      if(cmp>0) {
        if(native) status.textContent+=' · Bitte über IITC aktualisieren. Siehe „Jetzt aktualisieren“.';
        else installLink(channels[activeChannel],'Skript öffnen');
      }
    }
    function checkActive(force=false) {
      if(running) return running;
      const age=latest?Date.now()-latest.at:Infinity;
      if(!force && !checkFailed && age>=0 && age<6*3600000) { showResult(); return; }
      checkFailed=false;
      running=Promise.resolve().then(()=>fetchVersion(channels[activeChannel],new AbortController(),force))
        .then(version=>{
          if(!version) throw Error();
          latest={version,at:Date.now()};
          try { localStorage.setItem(cacheKey,JSON.stringify(latest)); } catch {}
        }).catch(()=>{checkFailed=true;})
        .finally(()=>{running=null;showResult();});
      showResult();
      return running;
    }
    async function selectChannel(id) {
      cancelCheck();
      selectedChannel=id;
      const seq=checkId, target=channels[id], status=el('ChannelStatus');
      el('Install').hidden=true;
      el('Address').hidden=true;
      el('CopyLink').textContent='URL kopieren';
      el('Check').hidden=id!==activeChannel;
      for(const [key,c] of Object.entries(channels)) {
        const button=el(c.name);
        button.textContent=c.name+(key===activeChannel?' · aktiv':'');
        button.classList.toggle('active',key===id);
        button.setAttribute?.('aria-pressed',String(key===id));
      }
      if(id===activeChannel) { showResult(); return; }
      status.textContent=target.name+' wird auf GitHub geprüft …';
      try {
        controller=new AbortController();
        const version=await fetchVersion(target,controller,false);
        if(seq!==checkId) return;
        if(!version) {
          status.textContent='Noch keine '+target.name+'-Version verfügbar. '+channels[activeChannel].name+' bleibt aktiv.';
          return;
        }
        status.textContent=target.name+' '+version+' verfügbar. Zum Wechsel einmal in IITC installieren.';
        if(native) status.textContent+=' Vor dem Kanalwechsel doppelte Kopien vermeiden.';
        else installLink(target,'Skript öffnen');
      } catch {
        if(seq===checkId) status.textContent='GitHub-Prüfung fehlgeschlagen. Zum Wiederholen erneut auf '+target.name+' tippen.';
      }
    }
    el('Check').onclick=()=>checkActive(true);
    el('Updates').onclick=()=>showChannels(el('Channels').hidden);
    el('Stable').onclick=()=>selectChannel('stable');
    el('Beta').onclick=()=>selectChannel('beta');
    el('CopyLink').onclick=async()=>{
      const seq=checkId;
      try {
        await navigator.clipboard.writeText(el('Address').value);
        if(seq===checkId) el('CopyLink').textContent='Kopiert ✓';
      } catch {
        if(seq!==checkId) return;
        const input=el('Address');
        input.hidden=false; input.focus(); input.select();
        el('CopyLink').textContent='URL manuell kopieren';
      }
    };

    // On IITC Mobile the host checks enabled user plugins at its configured interval,
    // replaces the original file and offers a reload. Do not fetch a second copy automatically.
    return ()=>native?showResult():checkActive(false);
    })();
    const body=box.querySelector('.body');
    // Work in map pixels, clipped to the visible viewport and mobile toolbars.
    const host=map.getContainer(), head=box.querySelector('.dn-head');
    const viewport=window.visualViewport;
    const frameKey=storage+'.window';
    let pos=null,size=null,drag=null,frame=0;
    try {
      const v=JSON.parse(localStorage.getItem(frameKey)||'null');
      if(v&&Number.isFinite(v.x)&&Number.isFinite(v.y)){
        pos={x:v.x,y:v.y};
        if(Number.isFinite(v.width)&&Number.isFinite(v.height)&&v.width>0&&v.height>0)
          size={width:v.width,height:v.height};
      }
    } catch {}
    function saveFrame(){
      try {
        if(pos) localStorage.setItem(frameKey,JSON.stringify({...pos,...size}));
        else localStorage.removeItem(frameKey);
      } catch {}
    }
    function bounds(){
      const r=host.getBoundingClientRect();
      const vx=viewport?.offsetLeft||0, vy=viewport?.offsetTop||0;
      const mobile=window.matchMedia('(pointer:coarse),(max-width:900px)').matches;
      const left=Math.max(0,vx-r.left)+8, top=Math.max(0,vy-r.top)+8;
      const right=Math.min(host.clientWidth,vx+(viewport?.width||innerWidth)-r.left)-8;
      const bottom=Math.min(host.clientHeight,vy+(viewport?.height||innerHeight)-r.top);
      const h=bottom-top;
      const reserve=mobile?Math.min(96,Math.max(8,h-164)):30;
      return {mobile,left,top,right,h,maxW:right-left,maxH:h-reserve};
    }
    const fit=(n,min,max)=>Math.min(max,Math.max(min,n));
    function place(){
      if(!active||!host?.getBoundingClientRect) return;
      const {mobile,left,top,right,h,maxW,maxH}=bounds();
      if(maxW<=0||maxH<=0) return;
      const height=size?fit(size.height,180,maxH):fit(h*(mobile ? .62 : .72),54,maxH);
      box.style.width=fit(size?.width??316,280,maxW)+'px';
      box.style.maxHeight=(body.hidden?maxH:height)+'px';
      box.style.height=size&&!body.hidden?height+'px':'auto';
      const maxX=right-box.offsetWidth,maxY=top+maxH-box.offsetHeight;
      box.style.left=fit(pos?.x??maxX,left,maxX)+'px';
      box.style.top=fit(pos?.y??(mobile?top+48:maxY),top,maxY)+'px';
    }
    function queuePlace(){
      if(!frame) frame=requestAnimationFrame(()=>{frame=0;place()});
    }
    const rect=()=>({x:box.offsetLeft,y:box.offsetTop,width:box.offsetWidth,height:box.offsetHeight});
    function adjust(kind,r,dx,dy){
      const {left,top,maxW,maxH}=bounds();
      if(maxW<=0||maxH<=0) return;
      if(kind==='move'){
        pos={x:fit(r.x+dx,left,left+maxW-r.width),y:fit(r.y+dy,top,top+maxH-r.height)};
      } else {
        const west=kind==='west';
        const width=fit(r.width+(west?-dx:dx),280,maxW),height=fit(r.height+dy,180,maxH);
        size={width,height};
        pos={x:fit(west?r.x+r.width-width:r.x,left,left+maxW-width),y:fit(r.y,top,top+maxH-height)};
      }
      queuePlace();
    }
    const observer=window.ResizeObserver?new ResizeObserver(queuePlace):null;
    function stopDrag(e){
      if(!drag||(e&&drag.id!==e.pointerId)) return;
      drag=null;head.classList.remove('moving');saveFrame();
    }
    for(const kind of ['move','west','east']){
      const handle=kind==='move'?head:el(kind);
      handle.addEventListener('pointerdown',e=>{
        if(drag||!e.isPrimary||e.button!==0||e.target.closest('button')) return;
        e.stopPropagation();e.preventDefault();
        handle.setPointerCapture(e.pointerId);
        drag={id:e.pointerId,x:e.clientX,y:e.clientY,r:rect()};
        if(kind==='move') head.classList.add('moving');
      });
      handle.addEventListener('pointermove',e=>{
        if(drag?.id===e.pointerId) adjust(kind,drag.r,e.clientX-drag.x,e.clientY-drag.y);
      });
      for(const event of ['pointerup','lostpointercapture','pointercancel']) handle.addEventListener(event,stopDrag);
      if(kind!=='move') handle.addEventListener('keydown',e=>{
        const delta={ArrowLeft:[-12,0],ArrowRight:[12,0],ArrowUp:[0,-12],ArrowDown:[0,12]}[e.key];
        if(!delta||drag) return;
        e.preventDefault();e.stopPropagation();adjust(kind,rect(),...delta);place();saveFrame();
      });
    }
    el('home').onclick=()=>{stopDrag();pos=size=null;saveFrame();place()};
    L.DomEvent.disableClickPropagation(box);
    L.DomEvent.disableScrollPropagation(box);
    const ll=p=>[p.lat,p.lng];
    const fmt=new Intl.NumberFormat('de-DE',{minimumFractionDigits:2,maximumFractionDigits:2});
    const compare=(a,b)=>'Kugel '+fmt.format(dist(a,b))+' m · WGS84 ≈ '+fmt.format(wgs84(a,b))+' m';
    const meters=(a,b)=>Math.round(dist(a,b)).toLocaleString('de-DE')+' m';
    function remember(id) {
      const marker=window.portals?.[id];
      if(!marker) return cache.get(id);
      const {lat,lng}=marker.getLatLng();
      if(!Number.isFinite(lat+lng)) return;
      const title=marker.options?.data?.title;
      let p=cache.get(id);
      if(!p||p.lat!==lat||p.lng!==lng) {
        p=point(id,title||lat.toFixed(5)+', '+lng.toFixed(5),lat,lng);
        cache.set(id,p);
      } else if(title) p.name=title;
      return p;
    }
    function collect() {
      if(!active) return;
      for(const id of Object.keys(window.portals||{})) remember(id);
      counts();
    }
    function counts(){
      put('count',cache.size+' Portale in der Sitzung · '+skip.size+' Richtungen ausgeschlossen');
    }
    const localKey=storage+'.confirmedKeys';
    const blocked=new Set(), absent=new Set();
    const absentKey=storage+'.absentKeys';
    try {
      const ids=JSON.parse(localStorage.getItem(absentKey)||'[]');
      if(Array.isArray(ids)) for(const id of ids) if(typeof id==='string') absent.add(id);
    } catch {put('keywarn','Fehlende Schlüssel nicht lesbar.');}
    let confirmed=new Set(),choice=null;
    try {
      const ids=JSON.parse(localStorage.getItem(localKey)||'[]');
      if(Array.isArray(ids)) confirmed=new Set(ids.filter(id=>typeof id==='string'));
    } catch {put('keywarn','Lokale Schlüsselbestätigungen nicht lesbar.');}
    const profile=()=>el('profile').value||'safe';
    const options=()=>({radius:+el('radius').value,limit:+el('limit').value,long:profile()!=='regular',
      profile:profile(),assisted:el('assisted').checked && ['safe','hop'].includes(profile())});
    function inventory(){
      const raw=window.plugin.keys?.keys;
      const keys=new Set(confirmed);
      if(raw) for(const [id,n] of Object.entries(raw)) if(Number.isSafeInteger(+n)&&+n>0) keys.add(id);
      return keys;
    }
    const routing=()=>({...options(),keys:inventory(),blocked:new Set(blocked)});
    function keyStatus(id){
      const raw=window.plugin.keys?.keys?.[id];
      if(Number.isSafeInteger(+raw)&&+raw>0) return raw+' × laut IITC Keys';
      if(confirmed.has(id)) return 'lokal bestätigt';
      return absent.has(id)||raw===0||raw==='0'?'Schlüssel fehlt':'Schlüssel ungeklärt';
    }
    function markKey(id,value){
      if(value){confirmed.add(id);absent.delete(id);blocked.delete(id);}
      else {confirmed.delete(id);if(value===false) absent.add(id);else absent.delete(id);}
      try {localStorage.setItem(localKey,JSON.stringify([...confirmed]));localStorage.setItem(absentKey,JSON.stringify([...absent]));put('keywarn','');}
      catch {put('keywarn','Schlüsseländerung nur für diese Sitzung.');}
      keyChanged();
    }
    function needs(list,opt){
      const jumps=[];
      for(let i=1;i<list.length;i++) if(!regular(list[i-1],list[i],opt.radius)) jumps.push({portal:list[i],step:i});
      return jumps;
    }
    function describe(list,opt){
      const jumps=needs(list,opt),missing=jumps.filter(j=>!opt.keys.has(j.portal.id));
      return {jumps,missing};
    }
    function keyButton(host,label,fn){
      const b=document.createElement('button');
      b.textContent=label;b.onclick=fn;host.append(b);return b;
    }
    function keyActions(host,p,opt,showName=true){
      const id=p.id,raw=window.plugin.keys?.keys?.[id];
      const imported=Number.isSafeInteger(+raw)&&+raw>0;
      const note=document.createElement('div');note.className='note';
      note.textContent=(showName?'Schlüssel für '+p.name:'Schlüssel')+' · '+keyStatus(id);
      host.append(note);
      if(imported){
        if(confirmed.has(id)) keyButton(host,'Lokale Bestätigung entfernen',()=>markKey(id,null));
        return;
      }
      const group=document.createElement('div');group.className='key-actions';
      for(const yes of [true,false]){
        const label=yes?'Vorhanden':'Nicht vorhanden';
        const chosen=yes?confirmed.has(id):!confirmed.has(id)&&(absent.has(id)||raw===0||raw==='0');
        const b=keyButton(group,(chosen?'✓ ':'')+label,()=>markKey(id,yes));
        b.setAttribute?.('aria-label',p.name+' · Schlüssel '+label.toLowerCase());
        b.setAttribute?.('aria-pressed',String(chosen));
      }
      host.append(group);
      if(host!==el('selectedkey')&&opt.assisted&&!opt.keys.has(id)){
        const avoid=keyButton(host,'Ohne diesen Schlüssel neu planen',()=>{blocked.add(id);return plan();});
        avoid.className='dn-avoid';avoid.disabled=!!scan;
      }
    }
    function keyPanel(){
      const opt=routing(),{jumps,missing}=describe(path,opt);
      const usesKeys=['safe','hop'].includes(opt.profile);
      el('assistrow').hidden=!usesKeys;
      const hints={regular:'Nur reguläre Sprünge.',safe:'Regulär bevorzugt.',hop:'Möglichst wenige Sprünge.',theory:'Theoretisch · ohne Schlüsselprüfung.'};
      const hint=opt.assisted?(opt.profile==='hop'?'Wenigste Sprünge, auch mit neuen Schlüsseln.':'Neue Schlüssel nur bei Bedarf.'):hints[opt.profile];
      put('keyinfo',hint+(usesKeys?' '+(window.plugin.keys?.keys?'IITC Keys':'Lokal')+' · '+opt.keys.size+' Portale mit Schlüssel.':''));
      const target=selected&&jumps.find(j=>j.portal.id===selected.id);
      put('keywhere',target?selected.name+' · Schlüssel bei Sprung '+target.step+' bearbeiten.':selected?'':'Für weitere Schlüssel ein Portal auf der Karte auswählen.');
      el('selectedkey').hidden=!selected||!!target;
      el('selectedkey').replaceChildren();
      if(!el('selectedkey').hidden) keyActions(el('selectedkey'),selected,opt);
      el('unblock').hidden=!blocked.size;
      el('comparemode').hidden=!path[1]||!usesKeys||!!scan||!!choice;
      put('comparemode',opt.profile==='safe'?'Mit Hoptimized vergleichen':'Mit Safe vergleichen');
      el('regularscan').hidden=!path[1]||!usesKeys||!jumps.length||!!scan;
      el('take').hidden=!choice;
      put('variant',choice?.label||'');
      const list=el('needlist');list.replaceChildren();
      el('needs').hidden=!jumps.length;
      put('needtitle',jumps.length+(jumps.length===1?' langer Sprung · ':' lange Sprünge · ')+(missing.length?missing.length+' Schlüssel offen':'alle Schlüssel erfasst'));
      const next=el('nextkey');next.replaceChildren();
      const first=jumps[0]?.step===1;
      next.hidden=!first;
      if(first) keyActions(next,jumps[0].portal,opt);
      const later=jumps.filter(j=>j.step!==1);
      el('otherkeys').hidden=!later.length;
      put('othersummary',first?'Weitere Schlüssel für diese Route':'Schlüssel für diese Route');
      put('neednote','Portal antippen, um es auf der Karte zu zeigen.');
      for(const {portal:p,step} of later){
        const row=document.createElement('div');row.className='dn-need';
        keyButton(row,step+'. '+p.name,()=>map.panTo(ll(p)));
        keyActions(row,p,opt,false);
        list.append(row);
      }
    }
    click('unblock',()=>{blocked.clear();render();});
    async function compareProfile(automatic=false){
      if(!path[1]||scan) return;
      const token=++run, opt=routing();
      opt.profile=opt.profile==='safe'?'hop':'safe';
      const alt=await route([...cache.values()],cache.get(start.id),cache.get(end.id),opt,skip,()=>run!==token);
      if(run!==token||scan) return;
      const {jumps,missing}=describe(alt,opt);
      const label=opt.profile==='hop'?'Hoptimized':'Safe';
      choice=null;el('take').hidden=true;
      if(!alt.length) return put('variant','Keine Alternative im erfassten Netz.');
      if(alt.length===path.length && jumps.length===needs(path,opt).length && missing.length===describe(path,opt).missing.length)
        return put('variant',automatic?'':label+' bringt hier keinen Vorteil.');
      choice={alt,opt,label:label+' · '+(alt.length-1)+' Sprünge · '+jumps.length+' lang · '+missing.length+' Schlüssel offen'};
      keyPanel();
    }
    click('comparemode',()=>compareProfile());
    click('take',()=>{
      if(!choice||scan) return;
      path=choice.alt;start=path[0];end=path[path.length-1];el('profile').value=choice.opt.profile;
      choice=null;resetMethods();checkpoint();message=remaining();render();
    });
    click('regularscan',async()=>{
      if(scan || !path[1]) return;
      const token=++run, opt={...routing(),profile:'regular',assisted:false};
      const alt=await route([...cache.values()],cache.get(start.id),cache.get(end.id),opt,skip,()=>run!==token);
      if(run!==token||scan||!foreground()) return;
      if(!alt.length) return startScan(true);
      choice={alt,opt,label:'Regulärer Umweg · '+(alt.length-1)+' Sprünge · keine Schlüssel nötig'};
      keyPanel();
    });
    function keyChanged(){
      if(!active) return;
      choice=null;run++;
      if(scan) endScan('Schlüssel geändert. Bitte neu planen.');
      if(path[1]) message='Bestand aktualisiert · '+remaining();
      else if(message==='Berechne …') message='Schlüssel geändert · bitte neu planen.';
      render();
    }
    for(const event of ['pluginKeysUpdateKey','pluginKeysRefreshAll']){
      try {window.addHook(event,keyChanged);} catch {}
    }

    // Keep an independent copy of the active flight. Never depend on unload events.
    const navKey=storage+'.navigation';
    const shortPoint=p=>p?{id:p.id,name:p.name,lat:p.lat,lng:p.lng}:null;
    const validModel=m=>m && typeof m.long==='boolean' && Number.isInteger(m.radius) &&
      m.radius>=400 && m.radius<=700 && Number.isInteger(m.limit) && m.limit>=800 && m.limit<=MAX_HOP;
    let locationPortal=null,reserve=[],previous=null,model={radius:500,limit:STANDARD_HOP,long:false};
    function checkpoint(discard=false) {
      const current=options();
      if(validModel(current)) model=current;
      if(discard || path.length) reserve=[];
      if(discard) previous=null;
      const flight={model,reserve,start:shortPoint(start),end:shortPoint(end),path:path.map(shortPoint),skip:[...skip]};
      if(path.length>1) previous=flight;
      const fallback=path.length?null:previous;
      el('resume').hidden=!fallback;
      try {
        localStorage.setItem(navKey,JSON.stringify({version:1,flight,fallback,location:shortPoint(locationPortal)}));
        put('navwarn','');
      } catch {put('navwarn','Route nicht gespeichert. Nach einem Neustart kann ein älterer Stand erscheinen.');}
    }
    function checkFlight(f) {
      const ok=p=>validPortal(p)&&p.id.length>0;
      if(!f || !validModel(f.model) || !Array.isArray(f.path) || !Array.isArray(f.skip) ||
         !f.skip.every(x=>typeof x==='string') || ![f.start,f.end].every(p=>p===null||ok(p)) ||
         !Array.isArray(f.reserve)||!f.reserve.every(ok)||!f.path.every(ok) || new Set(f.path.map(p=>p.id)).size!==f.path.length ||
         (f.path.length && (f.path.length<2 || f.start?.id!==f.path[0].id ||
          f.end?.id!==f.path[f.path.length-1].id))) throw Error();
    }
    function restoreFlight(f) {
      function unpack(p) {
        if(!p) return null;
        const obj=point(p.id,p.name,p.lat,p.lng);
        cache.set(p.id,obj);return obj;
      }
      model=f.model;
      el('radius').value=model.radius;el('limit').value=model.limit;el('profile').value=['safe','regular','hop','theory'].includes(model.profile)?model.profile:(model.long?'theory':'safe');
      el('assisted').checked=model.assisted===true;
      skip.clear();for(const key of f.skip) skip.add(key);
      reserve=f.reserve;reserve.forEach(unpack);
      path=f.path.map(unpack);
      start=path[0]||unpack(f.start);end=path[path.length-1]||unpack(f.end);
      if(path.length) previous=f;
      message=path.length?'Route wiederhergestellt · '+remaining():start||end?'Auswahl wiederhergestellt.':'';
      el('resume').hidden=!!path.length||!previous;
    }
    function remaining(){
      const n=path.length-1;
      return n+(n===1?' Sprung':' Sprünge')+' · '+Math.round(path.slice(1).reduce((s,p,i)=>s+dist(path[i],p),0)).toLocaleString('de-DE')+' m Flugstrecke';
    }
    function loadFlight(){
      try {
        const data=localStorage.getItem(navKey);
        if(!data) return;
        const state=JSON.parse(data);
        if(state.version!==1) throw Error();
        checkFlight(state.flight);
        if(state.fallback) {checkFlight(state.fallback);previous=state.fallback;}
        restoreFlight(state.flight);
        const p=state.location;
        if(validPortal(p)&&p.id){
          locationPortal=point(p.id,p.name,p.lat,p.lng);
          if(!cache.has(p.id)) cache.set(p.id,locationPortal);
        }
      } catch {put('navwarn','Gespeicherte Navigation konnte nicht geladen werden.');}
    }
    click('resume',()=>{
      choice=null;
      if(!previous) return;
      endScan();run++;armed='';resetMethods();el('scan').hidden=true;
      restoreFlight(previous);checkpoint();render();
    });
    click('locate',()=>{if(locationPortal) map.panTo(ll(locationPortal));});
    function icon(angle) {
      const rings=[[8,8],[32,8],[8,32],[32,32]].map(([x,y])=>`<circle cx="${x}" cy="${y}" r="5"/>`).join('');
      return L.divIcon({className:'dn-drone',iconSize:[32,32],iconAnchor:[16,46],html:`<svg width="32" height="32" viewBox="0 0 40 40" style="filter:drop-shadow(0 1px 2px #001)">
        <g fill="#071729" stroke="#16e2fa" stroke-width="3"><path d="M8 8L32 32M8 32L32 8"/>${rings}</g>
        <path fill="#071729" d="M9 20L14 11H26L31 20L26 29H14Z"/>
        <path fill="white" transform="rotate(${angle} 20 20)" d="M20 12L26 27L20 24L14 27Z"/></svg>`});
    }
    let pendingPortal=null, footprint;
    const manualKey=storage+'.manualVisits', overlayKey=storage+'.overlay';
    let manual=new Map(), visits=new Map(), readOnly=false;
    try {
      el('overlay').checked=localStorage.getItem(overlayKey)!=='0';
      const entries=JSON.parse(localStorage.getItem(manualKey)||'[]');
      if(!Array.isArray(entries)||!entries.every(e=>Array.isArray(e)&&typeof e[0]==='string'&&['Manuell','Drone Helper'].includes(e[1]))) throw Error();
      manual=new Map(entries);
    } catch {readOnly=true;put('visitInfo','Lokale Besuche nicht lesbar. Änderungen gesperrt.');}
    const landings=new Map();
    api.hasVisited=id=>visits.has(id);
    api.getVisitStats=id=>{
      const v=landings.get(id);
      return {visited:visits.has(id),confirmedCount:v?.count??0,
        firstConfirmedAt:v?.first??null,lastConfirmedAt:v?.last??null};
    };
    const additions=new Map();
    function refreshVisits(){
      additions.clear();
      const revoked=new Set();
      for(const r of Object.values(records)){
        if(r.result==='Rücknahme' && records[r.methods[1]]?.result==='Besuch' &&
           records[r.methods[1]].to.id===r.to.id) revoked.add(r.methods[1]);
      }
      visits=new Map(manual);
      landings.clear();
      let total=0;
      // The journal is keyed by jump ID, so a sync replay cannot add a second landing.
      for(const r of Object.values(records)){
        if(!r.to.id||revoked.has(r.id)) continue;
        if(r.result==='Besuch'){
          if(!additions.has(r.to.id)) additions.set(r.to.id,[]);
          additions.get(r.to.id).push(r);
        }else if(r.result!=='Erfolgreich') continue;
        const id=r.to.id,t=Date.parse(r.time);
        visits.set(id,'Bestätigt');
        total++;
        let v=landings.get(id);
        if(!v){
          v={count:0,first:r.time,last:r.time,portal:r.to};
          landings.set(id,v);
        }
        v.count++;
        if(t<Date.parse(v.first)) v.first=r.time;
        if(t>Date.parse(v.last)){v.last=r.time;v.portal=r.to;}
      }
      put('landings',total+' bestätigte Landungen · '+landings.size+' verschiedene Ziele');
      el('geo').disabled=!total;
      visitLabel();
      if(typeof window.CustomEvent==='function')
        window.dispatchEvent(new window.CustomEvent('droneNavigator:visitsChanged'));
    }
    let editId=null,shownId=null;
    function closeEntry(){
      editId=null;el('entry').hidden=true;el('when').value='';el('move').checked=false;
    }
    function visitLabel(){
      const id=selected?.id||null;
      if(id!==shownId){closeEntry();put('receipt','');shownId=id;}
      el('actions').hidden=!id;
      el('setpos').disabled=!id||locationPortal?.id===id;
      el('addvisit').disabled=!id||locked;
      if(editId&&editId===id){
        const selector=el('retract'), old=selector.value;
        selector.replaceChildren();
        const entries=additions.get(id)||[];
        el('corrections').hidden=!entries.length;
        for(const row of entries.slice().sort((a,b)=>Date.parse(b.time)-Date.parse(a.time))){
          const opt=document.createElement('option');
          opt.value=row.id;opt.textContent=new Date(row.time).toLocaleString('de-DE');
          selector.append(opt);
        }
        if(entries.some(r=>r.id===old)) selector.value=old;
      }
      const origin=visits.get(selected?.id),v=landings.get(selected?.id);
      el('visited').checked=!!origin;
      el('visited').disabled=!selected||readOnly||!!v;
      put('origin',v?v.count+'× bestätigt':origin||'');
      put('total','Gesamt · '+visits.size);
      const date=t=>new Date(t).toLocaleString('de-DE');
      put('dates',v?'Auswahl · '+(v.count>1?'Erstmals '+date(v.first)+' · ':'')+'Zuletzt '+date(v.last):'');
    }
    function geoData(){
      return JSON.stringify({type:'FeatureCollection',features:Array.from(landings,([guid,v])=>({
        type:'Feature',geometry:{type:'Point',coordinates:[v.portal.lng,v.portal.lat]},
        properties:{guid,name:v.portal.name,...api.getVisitStats(guid)}
      }))});
    }
    click('geo',async()=>{
      if(!landings.size) return;
      const data=geoData();
      try {
        const a=document.createElement('a');
        a.href=URL.createObjectURL(new Blob([data],{type:'application/geo+json'}));
        a.download='Drone-Landungen-'+new Date().toISOString().slice(0,10)+'.geojson';
        document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),60000);
        put('geoInfo','Download angefordert · '+landings.size+' Ziele');
      } catch {
        try {await navigator.clipboard.writeText(data);put('geoInfo','GeoJSON in die Zwischenablage kopiert.');}
        catch {put('geoInfo','Export fehlgeschlagen.');}
      }
    });
    function saveVisits(next,msg){
      try {localStorage.setItem(manualKey,JSON.stringify([...next]));}
      catch {visitLabel();return put('visitInfo','Speichern fehlgeschlagen.');}
      manual=next;refreshVisits();put('visitInfo',msg);
    }
    el('visited').onchange=()=>{
      if(el('visited').disabled||!selected) return visitLabel();
      const next=new Map(manual);
      if(el('visited').checked) next.set(selected.id,'Manuell'); else next.delete(selected.id);
      saveVisits(next,'');
    };
    click('helper',()=>{
      if(readOnly) return;
      const source=window.plugin.dh_visits?.droneVisited;
      if(!source) return put('visitInfo','Bitte Drone Helper für die Übernahme aktivieren.');
      const add=Object.keys(source).filter(id=>/^[a-f0-9]{32}\.[a-f0-9]{2}$/i.test(id)&&source[id]?.visited===true&&!visits.has(id));
      if(!add.length) return put('visitInfo','Keine neuen Besuchsmarkierungen gefunden.');
      if(!window.confirm(add.length+' neue Besuche lokal übernehmen? Drone Helper bleibt unverändert.')) return;
      const next=new Map(manual);
      for(const id of add) next.set(id,'Drone Helper');
      saveVisits(next,add.length+' Besuche übernommen.');
    });
    el('overlay').onchange=()=>{
      try {localStorage.setItem(overlayKey,el('overlay').checked?'1':'0');}
      catch {put('visitInfo','Anzeigeoption gilt nur für diese Sitzung.');}
      render();
    };
    function drawSelection(opts){
      visitLabel();
      if(!selected||!el('overlay').checked||!validModel(opts)) return;
      const key=[selected.lat,selected.lng,opts.radius].join('/');
      if(footprint?.key!==key) footprint={key,rings:coverage(selected,opts.radius).map(r=>[r])};
      const off={interactive:false,clickable:false,smoothFactor:0};
      L.polygon(footprint.rings,{...off,color:'#407e93',opacity:.36,weight:.7,fillColor:'#6999ad',fillOpacity:.18}).addTo(layer);
      for(const [radius,color] of [[opts.radius,'#1db6a8'],[opts.limit,'#f03737']])
        L.circle(ll(selected),{...off,radius,color,weight:2,fill:false}).addTo(layer);
    }
    function render() {
      if(!active) return;
      layer.clearLayers();
      counts();
      put('pick',armed?'Jetzt '+armed+' auf der Karte wählen':selected?'Auswahl · '+selected.name:'Portal auf der Karte auswählen');
      put('from','Start · '+(start?.name||'–'));
      put('to','Ziel · '+(end?.name||'–'));
      put('status',message);keyPanel();
      el('swap').disabled=!(start&&end);el('plan').disabled=!!scan||!(start&&end);
      put('position','Drohne · '+(locationPortal?.name||'Standort unbekannt'));
      el('locate').hidden=!locationPortal;
      el('next').hidden=path.length<2;
      if(end) L.circleMarker(ll(end),{radius:11,color:'#ffca66',fill:false,interactive:false}).addTo(layer);
      if(start&&start.id!==locationPortal?.id) L.circleMarker(ll(start),{radius:10,color:'#62e8f4',fill:false,interactive:false}).addTo(layer);
      if(locationPortal) L.marker(ll(locationPortal),{icon:icon(path[1]&&start?.id===locationPortal.id?bearing(start,path[1]):0),interactive:false,clickable:false,keyboard:false,zIndexOffset:900}).addTo(layer);
      const opts=options();
      drawSelection(opts);
      const valid=el('limit').validity.valid && opts.limit>=800;
      const extended=valid && opts.limit>STANDARD_HOP;
      el('range').classList.toggle('warn',extended||!valid);
      put('range',valid?'· '+opts.limit.toLocaleString('de-DE')+' m'+(extended?' · experimentell':''):'· 800–1.500 m eingeben');
      put('compare',path[1]?'Nächster Sprung · '+compare(path[0],path[1]):'Planung nach Kugeldistanz · Radius 6.371 km');
      el('steps').replaceChildren();
      for(let i=1;i<path.length;i++) {
        const a=path[i-1], b=path[i], normal=regular(a,b,opts.radius);
        const experimental=dist(a,b)>STANDARD_HOP;
        const back=skip.has(pair(b,a))?'ausgeschlossen':regular(b,a,opts.radius)?'regulär':dist(a,b)>opts.limit?'über Limit':'lang · '+keyStatus(a.id);
        const dnRouteType=normal?'regular':experimental?'experimental':'long';
        L.polyline([ll(a),ll(b)],{dnRouteType,color:colors[dnRouteType],weight:i===1?5:3,
          interactive:false,dashArray:normal?null:'7 7'}).addTo(layer);
        const btn=document.createElement('button');
        btn.textContent=i+'. '+b.name+' · '+meters(a,b)+' · '+(normal?'regulär':experimental?'experimentell':'lang')+(normal?'':' · '+keyStatus(b.id))+' · zurück '+back;
        btn.onclick=()=>map.panTo(ll(b));
        el('steps').append(btn);
        if(i===1) put('hint','Weiter zu '+b.name+' · '+meters(a,b)+(experimental?' · experimentell':'')+(normal?'':' · langer Sprung · unsicher')+(back==='regulär'?'':' · Rücksprung '+back));
      }
    }
    function clearPlan(msg='',discard=false) {
      choice=null;endScan();
      el('scan').hidden=true;
      resetMethods();run++; path=[]; message=msg; armed=''; checkpoint(discard);render();
    }
    async function plan(auto=false) {
      if(!start||!end) return;
      collect();
      start=cache.get(start.id); end=cache.get(end.id);
      if(start===end) return clearPlan('Start und Ziel sind identisch.');
      if(!el('radius').checkValidity()||!el('limit').checkValidity()||!el('radius').value||!el('limit').value)
        return clearPlan('Radius 400–700 m und Limit 800–1.500 m eingeben.');
      clearPlan('Berechne …');
      const token=run;
      const result=await route([...cache.values()],start,end,routing(),skip,()=>token!==run);
      if(token!==run) return;
      path=result;
      message=result.length?remaining():'Keine Route im erfassten Netz.';
      checkpoint();render();
      if(result.length && auto===true && ['safe','hop'].includes(profile()) && (options().assisted || inventory().size))
        await compareProfile(true);
      if(!result.length && auto===true) startScan();
      else if(!result.length) scanStatus('Keine lokale Route. „Route planen“ prüft das Zwischengebiet.');
    }
    const journalKey=storage+'.jumps', pref=storage+'.sync';
    const records=Object.create(null);
    const validPortal=p=>p && typeof p.id==='string' && typeof p.name==='string' &&
      Number.isFinite(p.lat) && Number.isFinite(p.lng) && Math.abs(p.lat)<=90 && Math.abs(p.lng)<=180;
    const valid=(id,r)=>/^[a-f0-9-]{36}$/.test(id) && r?.id===id && r.version===1 &&
      Number.isFinite(Date.parse(r.time)) && validPortal(r.from) && validPortal(r.to) &&
      Array.isArray(r.methods) && r.methods.every(m=>typeof m==='string') && typeof r.result==='string' &&
      (!['Besuch','Rücknahme'].includes(r.result) || (r.to.id && r.from.id===r.to.id && r.methods[0]==='Manuell' &&
        (r.result==='Besuch'||/^[a-f0-9-]{36}$/.test(r.methods[1])))) &&
      Number.isFinite(r.sphereM) && Number.isFinite(r.wgs84M);
    let warning='',locked=false;
    try {
      const legacy=JSON.parse(localStorage.getItem(storage)||'[]');
      if(Array.isArray(legacy)) log=legacy.filter(x=>typeof x==='string');
      const saved=JSON.parse(localStorage.getItem(journalKey)||'{}');
      for(const [id,r] of Object.entries(saved)) {
        if(!valid(id,r)) throw Error();
        records[id]=r;
      }
      el('sync').checked=localStorage.getItem(pref)==='1';
    } catch {locked=true;warning='Lokaler Speicher nicht lesbar · Änderungen nur im Arbeitsspeicher. ';}
    const rows=()=>Object.values(records).sort((a,b)=>Date.parse(b.time)-Date.parse(a.time));
    function history(save=false) {
      refreshVisits();
      if(save && !locked) {
        try {localStorage.setItem(journalKey,JSON.stringify(records));warning='';}
        catch {warning='Speichern fehlgeschlagen · bitte exportieren. ';}
      }
      const list=rows();
      const lines=list.slice(0,100).map(r=>['Besuch','Rücknahme'].includes(r.result)?
        new Date(r.time).toLocaleString('de-DE')+' · '+r.to.name+' · '+(r.result==='Besuch'?'Manueller Besuch':'Rücknahme vom '+(records[r.methods[1]]?new Date(records[r.methods[1]].time).toLocaleString('de-DE'):'anderen Gerät')):
        [new Date(r.time).toLocaleString('de-DE'),r.from.name+' → '+r.to.name,
        'Kugel '+fmt.format(r.sphereM)+' m · WGS84 ≈ '+fmt.format(r.wgs84M)+' m',r.methods.join(' → '),r.result].join(' · '));
      el('history').replaceChildren();
      for(const row of [warning+'Protokoll · '+(list.length+log.length)+' Einträge · Anzeige max. 100',...[...lines,...log].slice(0,100)]) {
        const div=document.createElement('div');div.textContent=row;div.style.margin='7px 0';el('history').append(div);
      }
    }
    const bridge=syncJournal(api,'droneNavigator','jumps',records,valid,()=>history(true),t=>put('state',t));
    el('sync').onchange=()=>{
      const toggle=el('sync');
      if(toggle.checked&&!window.confirm('Sprünge, manuelle Besuche und Rücknahmen einschließlich Portalorten und Zeitangaben über IITC Sync mit Google Drive abgleichen?')) {
        toggle.checked=false;return;
      }
      bridge.set(toggle.checked);
      try {localStorage.setItem(pref,toggle.checked?'1':'0');}
      catch {put('state','Einstellung konnte nicht gespeichert werden.');}
    };
    function exportData() {return JSON.stringify({version:1,jumps:rows(),legacy:log},null,2);}
    click('copy',async()=>{
      const data=exportData();
      try {await navigator.clipboard.writeText(data);put('feedback','JSON kopiert');}
      catch {const t=el('json');t.value=data;t.hidden=false;t.focus();t.select();put('feedback','Bitte Text manuell kopieren');}
    });
    click('download',()=>{
      const a=document.createElement('a');
      a.href=URL.createObjectURL(new Blob([exportData()],{type:'application/json'}));
      a.download='Drone-Navigator-'+new Date().toISOString().slice(0,10)+'.json';
      document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),60000);
      put('feedback','Falls kein Download startet, bitte „JSON kopieren“ nutzen.');
    });
    // Only merge journal entries. No route or preference can be changed by an import.
    let pending=null,readToken=0;
    function cancelImport(note=''){
      readToken++;pending=null;el('apply').disabled=true;put('preview',note);
    }
    function parseBackup(text) {
      const data=JSON.parse(text.trim());
      if(data?.version!==1||!Array.isArray(data.jumps)||!Array.isArray(data.legacy)||
         !data.legacy.every(x=>typeof x==='string')) throw Error();
      const add=Object.create(null), old=new Set(log), extra=[];
      let duplicates=0,conflicts=0;
      const canonical=r=>JSON.stringify([r.time,shortPoint(r.from),shortPoint(r.to),r.methods,r.result,
        r.sphereM,r.wgs84M,r.model?.radius,r.model?.limit,r.model?.long]);
      for(const row of data.jumps) {
        if(!row || typeof row.id!=='string' || !valid(row.id,row) || !row.from.id || !row.to.id ||
          typeof row.time!=='string'||!row.methods.length||!validModel(row.model)||
          row.sphereM<0||row.wgs84M<0||!row.result) throw Error();
        const known=records[row.id]||add[row.id];
        if(!known) add[row.id]=row;
        else if(canonical(known)===canonical(row)) duplicates++;
        else conflicts++;
      }
      for(const line of data.legacy) {
        if(old.has(line)) duplicates++;
        else {extra.push(line);old.add(line);}
      }
      const count=Object.keys(add).length;
      return {add,extra,count,summary:count+' neue Einträge · '+extra.length+' neue Altzeilen · '+duplicates+
        ' doppelt · '+conflicts+' Konflikte (übersprungen)'};
    }
    function previewImport(){
      cancelImport();
      if(locked) return put('preview','Speicher nicht lesbar. Import gesperrt.');
      try {
        const text=el('paste').value;
        const result=parseBackup(text);
        pending={text,summary:result.summary};
        put('preview',result.summary);
        el('apply').disabled=!(result.count||result.extra.length);
      } catch {put('preview','Ungültiger Protokollexport. Keine Daten geändert.');}
    }
    el('paste').oninput=()=>cancelImport();
    el('file').onchange=async()=>{
      const file=el('file').files[0];
      cancelImport();if(!file) return;
      const token=readToken;
      try {
        const text=await file.text();
        if(token!==readToken) return;
        el('paste').value=text;previewImport();
      } catch {if(token===readToken) put('preview','Datei nicht lesbar. Bitte JSON einfügen.');}
    };
    click('inspect',previewImport);
    click('cancel',()=>{cancelImport();el('paste').value=el('file').value='';});
    click('apply',()=>{
      if(!pending||pending.text!==el('paste').value) return previewImport();
      const result=parseBackup(pending.text);
      if(result.summary!==pending.summary) return previewImport();
      if(el('sync').checked && result.count && !window.confirm('Neue Einträge auch über IITC Sync abgleichen? Zum rein lokalen Import zuerst Sync ausschalten.')) return;
      let old,changed=false;
      try {
        old=localStorage.getItem(storage);
        if(result.extra.length) {localStorage.setItem(storage,JSON.stringify(log.concat(result.extra)));changed=true;}
        if(result.count) localStorage.setItem(journalKey,JSON.stringify({...records,...result.add}));
      } catch {
        if(changed) {
          try {if(old===null) localStorage.removeItem(storage);else localStorage.setItem(storage,old);}
          catch {return cancelImport('Speicherfehler. Bitte Altzeilen nach Neustart prüfen.');}
        }
        return cancelImport('Import nicht gespeichert. Bitte freien Speicher prüfen.');
      }
      Object.assign(records,result.add);log=log.concat(result.extra);
      history();if(result.count) bridge.push();
      el('paste').value=el('file').value='';
      cancelImport('Übernommen · '+result.summary);
    });
    const sequence=[];
    function resetMethods(){sequence.length=0;el('method').selectedIndex=0;put('sequence','');}
    click('append',()=>{
      const m=el('method').value;
      if(m==='Direkt') return;
      sequence.push(m);put('sequence',sequence.join(' → ')+' →');el('method').selectedIndex=0;
    });
    click('undo',resetMethods);
    function allowMove(p){
      return !((end||previous||scan)&&start?.id!==p.id) ||
        window.confirm('Standort auf „'+p.name+'“ setzen und die bisherige Routenplanung verwerfen?');
    }
    function setLocation(p){
      locationPortal=p;
      if(start?.id===p.id){checkpoint();render();return;}
      start=p;end=null;skip.clear();blocked.clear();clearPlan('Standort übernommen.',true);
    }
    click('setpos',()=>{
      if(selected&&allowMove(selected)){closeEntry();setLocation(selected);put('receipt','Standort gesetzt · kein Besuch gezählt.');}
    });
    click('addvisit',()=>{
      if(!selected||locked) return;
      if(editId) return closeEntry();
      editId=selected.id;el('entry').hidden=false;put('receipt','');visitLabel();
    });
    click('cancelvisit',closeEntry);
    function saveEntry(undo){
      if(!selected||selected.id!==editId||locked) return;
      const p=selected, target=undo?records[el('retract').value]:null;
      const input=el('when'),time=!undo&&input.value?new Date(input.value):new Date();
      if(!undo&&(!input.checkValidity()||!Number.isFinite(+time)||+time>Date.now()))
        return put('receipt','Bitte eine gültige Besuchszeit bis jetzt wählen.');
      const move=!undo&&el('move').checked;
      if(undo){
        if(!target||!additions.get(p.id)?.includes(target)) return;
        if(!window.confirm('Besuch bei „'+p.name+'“ vom '+new Date(target.time).toLocaleString('de-DE')+' zurücknehmen? Der Standort bleibt erhalten.')) return;
      }else if(move&&!allowMove(p)) return;
      // The v1 journal requires two endpoints. A manual entry represents a single place.
      const id=crypto.randomUUID?.()||Array.from(crypto.getRandomValues(new Uint8Array(18)),x=>x.toString(16).padStart(2,'0')).join('');
      const row={version:1,id,time:time.toISOString(),from:shortPoint(p),to:shortPoint(p),
        result:undo?'Rücknahme':'Besuch',methods:undo?['Manuell',target.id]:['Manuell'],
        sphereM:0,wgs84M:0,model:{...model}};
      try {localStorage.setItem(journalKey,JSON.stringify({...records,[id]:row}));}
      catch {return put('receipt','Speichern fehlgeschlagen. Keine Änderung.');}
      records[id]=row;closeEntry();warning='';
      if(move) setLocation(p);
      history();bridge.push();
      put('receipt',undo?'Besuch zurückgenommen.':'Besuch gespeichert.');
    }
    click('savevisit',()=>saveEntry(false));
    click('revoke',()=>saveEntry(true));
    function record(ok) {
      if(!path[1]) return;
      if(!validModel(options())) return put('status','Bitte zuerst die Reichweite korrigieren.');
      if(scan) return;choice=null;run++;
      const [a,b]=path;
      const result=ok?'Erfolgreich':el('result').value;
      const portal=({id,name,lat,lng})=>({id,name,lat,lng});
      const methods=[...sequence], m=el('method').value;
      if(!methods.length || m!=='Direkt') methods.push(m);
      const id=crypto.randomUUID?.() || Array.from(crypto.getRandomValues(new Uint8Array(18)),x=>x.toString(16).padStart(2,'0')).join('');
      records[id]={version:1,id,time:new Date().toISOString(),from:portal(a),to:portal(b),
        sphereM:dist(a,b),wgs84M:wgs84(a,b),methods,result,model:options()};
      resetMethods();
      if(ok) {
        locationPortal=start=b;path.shift();
        if(!path[1]) {
          end=null;skip.clear();clearPlan('Ziel erreicht · Sprung bestätigt.',true);
        } else {
          message=remaining();checkpoint();render();
        }
      } else {
        skip.add(pair(a,b));previous=null;reserve=path.slice(1,-1).map(shortPoint);
        path=[];checkpoint();
      }
      history(true);bridge.push();
      if(!ok) return plan();
    }
    function choose(which,p) {
      if(!p) {armed=which;render();return;}
      if((which==='Start'?start:end)?.id===p.id) {armed='';render();return;}
      if(which==='Start') start=p; else end=p;
      clearPlan();
    }
    function click(id,fn) {el(id).onclick=fn;}
    click('fold',()=>{body.hidden=!body.hidden;el('west').hidden=el('east').hidden=body.hidden;put('fold',body.hidden?'+':'−');head.classList.toggle?.('collapsed',body.hidden);el('fold').ariaLabel=el('fold').title=body.hidden?'Aufklappen':'Einklappen';place()});
    click('start',()=>choose('Start',selected));
    click('end',()=>choose('Ziel',selected));
    click('swap',()=>{[start,end]=[end,start];plan()});
    click('plan',()=>{if(!scan) return plan(true);});
    click('reset',()=>{
      if((start||end||previous)&&!window.confirm('Route und Ausschlüsse zurücksetzen? Das Protokoll bleibt erhalten. Neuer Start · '+(locationPortal?.name||start?.name||'–'))) return;
      start=locationPortal||start;end=selected=pendingPortal=null;skip.clear();blocked.clear();clearPlan('Route zurückgesetzt.',true);
    });
    click('ok',()=>record(true));
    click('fail',()=>record(false));
    click('unskip',()=>{skip.clear();checkpoint();if(start&&end)plan();else render()});
    click('clear',()=>{
      if(el('sync').checked) return put('feedback','Bitte zuerst Sync ausschalten.');
      if(locked || !window.confirm('Protokoll und daraus abgeleitete Besuche lokal löschen? Manuelle und übernommene Haken bleiben erhalten. Bei erneutem Sync können Cloud-Einträge zurückkehren.')) return;
      try {localStorage.removeItem(storage);localStorage.removeItem(journalKey);}
      catch {return put('feedback','Löschen fehlgeschlagen.');}
      log=[];for(const id of Object.keys(records)) delete records[id];
      el('json').value='';el('json').hidden=true;put('feedback','Lokal gelöscht.');history();
    });
    for(const id of ['radius','limit','profile','assisted']) el(id).oninput=()=>{
      if(!validModel(options())) {put('status','Radius 400–700 m und Limit 800–1.500 m eingeben.');return;}
      clearPlan('Modell geändert · bitte neu planen.');
    };
    window.addHook('portalSelected',data=>{
      if(!active) return;
      pendingPortal=data?.selectedPortalGuid||null;
      selected=pendingPortal?remember(pendingPortal):null;
      if(selected) pendingPortal=null;
      if(armed&&selected) choose(armed,selected);
      else render();
    });
    // One foreground scan, one IITC viewport at a time. Never issue Intel requests.
    const batchSize=12, bands=[0,1,-1,2,-2], covered=new Set();
    let scan=null,notBefore=0,refresh=null;
    const request=()=>window.IITC?.map?.request || window.mapDataRequest;
    const foreground=()=>active && !document.hidden;
    function scanStatus(note) {
      message=note;put('status',note);put('progress',note);
      el('progress').hidden=!scan;el('status').hidden=!!scan;
    }
    function readyZoom(){
      const tiles=window.IITC?.map?.tiles;
      const params=tiles?.params||window.TILE_PARAMS;
      for(let z=Math.max(15,Math.ceil(map.getMinZoom?.()||0));z<=Math.min(22,map.getMaxZoom());z++){
        const info=tiles?.getDataZoomParameters?.(z) ?? window.getDataZoomTileParameters?.(z);
        if(info ? info.hasPortals!==false && !info.level : z>=(params?.ZOOM_TO_LINK_LENGTH?.length||0)) return z;
      }
    }
    function startScan(regularOnly=false){
      if(!foreground()||scan) return;
      try {
        const zoom=readyZoom();
        if(zoom==null) return scanStatus('Keine geeignete Zoomstufe für vollständige Portaldaten verfügbar.');
        const {x:w,y:h}=map.getSize();
        if(!(w>0 && h>0)) return scanStatus('Karte noch nicht bereit. Bitte erneut planen.');
        const a=map.project(ll(start),zoom),b=map.project(ll(end),zoom);
        const world=map.options.crs.scale(zoom);
        let x=b.x-a.x; x-=Math.round(x/world)*world;
        const y=b.y-a.y,dx=x/w,dy=y/h;
        const n=Math.max(1,Math.ceil(Math.max(Math.abs(dx),Math.abs(dy))/.72));
        if(!Number.isSafeInteger(n)) throw Error();
        // Offset parallel strips in viewport units, without building a huge list.
        const len=Math.hypot(dx,dy);
        const px=len?-dy/len:1,py=len?dx/len:0;
        function target(i){
          const strip=Math.floor(i/n),offset=bands[strip]*.68;
          const t=strip%2?1-(i%n+.5)/n:(i%n+.5)/n;
          const u=a.x+x*t+px*offset*w,v=a.y+y*t+py*offset*h;
          const key=[zoom,w,h,Math.round((u%world+world)%world),Math.round(v)].join('/');
          return {key,center:map.unproject([u,v],zoom).wrap(),strip};
        }
        const s=scan={regularOnly,zoom,w,h,n,target,index:0,count:0,round:1,total:n*bands.length,
          original:map.getCenter(),before:map.getZoom(),phase:'new',moved:false};
        map.on('movestart',manualMove);
        map.on('resize',resizeScan);
        el('scan').hidden=false;put('scan','Scan stoppen');
        el('plan').disabled=true;
        choice=null;keyPanel();
        el('ok').disabled=el('fail').disabled=true;
        advance(s);
      } catch {stopWith('Scan konnte nicht gestartet werden. Kartendaten prüfen.');}
    }
    function endScan(note,restore=false){
      const s=scan;
      if(!s) return;
      scan=null;
      clearTimeout(s.timer);
      map.off('movestart',manualMove);map.off('resize',resizeScan);
      el('scan').hidden=true;el('continue').hidden=true;
      el('plan').disabled=!(start&&end);
      el('progress').hidden=true;el('status').hidden=false;
      el('ok').disabled=el('fail').disabled=false;
      keyPanel();
      if(note) scanStatus(note);
      if(restore && s.moved && foreground()){
        try {map.setView(s.original,s.before,{animate:false});}
        catch {scanStatus(message+' Kartenansicht bitte manuell zurücksetzen.');}
      }
    }
    function stopWith(note){
      if(scan) endScan(note);
      else scanStatus(note);
    }
    function manualMove(){if(scan&&!scan.moving) endScan('Scan durch Kartenbewegung gestoppt.');}
    function resizeScan(){if(scan) endScan('Kartengröße geändert. Bitte erneut planen.');}
    function interrupt(){
      if(!scan && message==='Berechne …'){run++;scanStatus('Planung unterbrochen. Bitte neu planen.');}
      if(scan) endScan('Scan im Hintergrund gestoppt. Bitte bei Bedarf neu planen.');
    }
    document.addEventListener?.('visibilitychange',()=>{if(document.hidden) interrupt();});
    window.addEventListener?.('pagehide',interrupt);
    function live(s){
      if(scan!==s) return false;
      if(!foreground()){interrupt();return false;}
      return true;
    }
    function schedule(s,delay,action){
      clearTimeout(s.timer);
      s.timer=setTimeout(()=>{
        if(!live(s)) return;
        try {action(s);} catch {endScan('Kartenprüfung abgebrochen. Daten unvollständig.');}
      },delay);
    }
    function fail(s,note){
      if(scan!==s) return;
      notBefore=Math.max(notBefore,Date.now()+15000);
      endScan(note+' Prüfung unvollständig. Kein automatischer Neuversuch.');
    }
    const progress=s=>'Durchgang '+s.round+' · '+s.count+'/'+batchSize;
    function advance(s){
      if(!live(s)) return;
      // Skip only views actually completed for this session and viewport size.
      let t;
      while(s.index<s.total){
        t=s.target(s.index);
        if(!covered.has(t.key)) break;
        s.index++;
      }
      if(s.index===s.total) return endScan(s.regularOnly?'Kein regulärer Umweg gefunden. Vorige Route bleibt aktiv.':'Keine Route im untersuchten Korridor gefunden.',true);
      if(s.count>=batchSize){
        s.phase='paused';el('continue').hidden=false;
        scanStatus(progress(s)+' · Weitere Gebiete noch ungeprüft.');
        return;
      }
      const delay=notBefore-Date.now();
      if(delay>0){
        s.phase='pause';
        scanStatus(progress(s)+' · Weiter in ca. '+Math.ceil(delay/1000)+' s');
        return schedule(s,delay,advance);
      }
      if(refresh){
        if(Date.now()-refresh.time>=30000) return fail(s,'Ladestatus unklar.');
        s.phase='busy';
        scanStatus('Warte auf den laufenden IITC-Ladevorgang …');
        return schedule(s,30000,()=>fail(s,'Zeitlimit beim Kartenladen.'));
      }
      s.targetView=t;s.index++;s.count++;
      s.phase='waiting';s.started=false;s.time=Date.now();
      scanStatus(progress(s)+' · '+(t.strip?'Umwege prüfen':'Direkten Korridor prüfen')+' · Zoom '+s.zoom);
      schedule(s,30000,()=>fail(s,'Zeitlimit beim Kartenladen.'));
      const before=map.getCenter(),sameZoom=map.getZoom()===s.zoom;
      s.moving=true;s.moved=true;
      try {
        map.setView(t.center,s.zoom,{animate:false});
      } finally {s.moving=false;}
      if(!live(s)||s.phase!=='waiting'||s.started) return;
      if(map.getZoom()!==s.zoom) return fail(s,'Zoomstufe nicht verfügbar.');
      // IITC can reuse fully loaded tiles without firing another refresh.
      const req=request(),loaded=req?.fetchedDataParams;
      const cached=loaded?.mapZoom===s.zoom && loaded.bounds?.contains?.(map.getBounds()) &&
        req.getStatus?.()?.short==='done';
      if(cached || (sameZoom && before.equals?.(t.center) && !refresh && (!req||req.getStatus?.()?.short==='done'))){
        completeView(s,true);
      }
    }
    async function completeView(s,cached=false){
      if(!live(s)||s.phase!=='waiting') return;
      clearTimeout(s.timer);s.phase='checking';
      const req=request();
      if(req?.failedTileCount || req?.staleTileCount) return fail(s,'Fehlende oder veraltete Kartendaten.');
      if(!cached){
        const elapsed=Math.max(0,Date.now()-s.time);
        notBefore=Date.now()+Math.min(15000,5000+Math.max(0,elapsed-2000));
      }
      try {
        collect();covered.add(s.targetView.key);
        const opts=routing();
        if(s.regularOnly) opts.profile='regular';
        const result=await route([...cache.values()],cache.get(start.id),cache.get(end.id),opts,skip,()=>scan!==s);
        if(!live(s)) return;
        if(result.length){
          if(s.regularOnly){
            choice={alt:result,opt:opts,label:'Regulärer Umweg · '+(result.length-1)+' Sprünge · keine Schlüssel nötig'};
            endScan('Reguläre Alternative gefunden. Auswahl unten.',true);return;
          }
          path=result;start=path[0];end=path[path.length-1];checkpoint();endScan(remaining(),true);render();
          if(['safe','hop'].includes(profile()) && (options().assisted || inventory().size)) await compareProfile(true);
          return;
        }
        advance(s);
      } catch {fail(s,'Fehler bei der Routenprüfung.');}
    }
    function bad(data){
      return data?.success===false || data?.error || data?.failedTileCount>0 ||
        [403,429,503].includes(Number(data?.status)) || data?.throttled;
    }
    window.addHook('mapDataRefreshStart',data=>{
      refresh={time:Date.now()};
      if(scan?.phase==='waiting' && (data?.mapZoom==null||data.mapZoom===scan.zoom)) scan.started=true;
    });
    window.addHook('requestFinished',data=>{
      if(bad(data)) refresh=null;
      if(scan && bad(data)) fail(scan,'IITC meldet einen Anfragefehler oder eine Beschränkung.');
    });
    window.addHook('mapDataRefreshEnd',data=>{
      refresh=null;
      collect();
      if(active&&pendingPortal&&cache.has(pendingPortal)){
        selected=cache.get(pendingPortal);pendingPortal=null;
        if(armed) choose(armed,selected); else render();
      }
      const s=scan;
      if(!s||!live(s)) return;
      if(bad(data)||request()?.failedTileCount||request()?.staleTileCount) return fail(s,'Kartendaten unvollständig.');
      if(s.phase==='waiting' && s.started && map.getZoom()===s.zoom) completeView(s);
      else if(s.phase==='busy'){
        s.phase='pause';notBefore=Math.max(notBefore,Date.now()+5000);
        schedule(s,5000,advance);
      }
    });
    click('scan',()=>endScan('Scan gestoppt. Untersuchung unvollständig.'));
    click('continue',()=>{
      const s=scan;
      if(!s||s.phase!=='paused'||!live(s)) return;
      s.count=0;s.round++;s.phase='new';el('continue').hidden=true;
      advance(s);
    });

    let toggleButton;
    if(typeof L.control==='function' && map.addLayer && map.removeLayer){
      const control=L.control({position:'topleft'});
      control.onAdd=()=>{
        const btn=document.createElement('button');
        btn.id='dn-map-toggle';btn.type='button';btn.textContent='DN';
        btn.title=btn.ariaLabel='Drone Navigator ein- oder ausblenden';
        btn.setAttribute('aria-pressed',String(active));
        L.DomEvent.disableClickPropagation(btn);
        btn.onclick=()=>active?map.removeLayer(layer):map.addLayer(layer);
        return toggleButton=btn;
      };
      control.addTo(map);
      el('close').hidden=!toggleButton;
      click('close',()=>map.removeLayer(layer));
    }
    function show(){
      toggleButton?.setAttribute('aria-pressed','true');
      if(active) return;
      checkForUpdates();
      active=true;map.getContainer().append(box);collect();
      selected=remember(window.selectedPortal);pendingPortal=selected?null:window.selectedPortal;render();
      observer?.observe(host);observer?.observe(box);
      window.addEventListener('resize',queuePlace);
      viewport?.addEventListener('resize',queuePlace);
      viewport?.addEventListener('scroll',queuePlace);
      place();
    }
    function hide(){
      toggleButton?.setAttribute('aria-pressed','false');
      endScan('Prüfung gestoppt.');active=false;run++;stopDrag();observer?.disconnect();
      window.removeEventListener('resize',queuePlace);
      viewport?.removeEventListener('resize',queuePlace);
      viewport?.removeEventListener('scroll',queuePlace);
      box.remove();layer.clearLayers();if(message==='Berechne …')message='Bitte neu planen.';}
    loadFlight();
    history();
    bridge.set(el('sync').checked);
    setTimeout(bridge.connect,0);
    if(window.VALID_HOOKS?.includes?.('pluginSyncReady')) window.addHook('pluginSyncReady',bridge.connect);
    layer.on('add',show);layer.on('remove',hide);
    window.addLayerGroup('Drone Navigator',layer,false);
    if(map.hasLayer(layer)) show();
  }
  setup.info=info;
  (window.bootPlugins=window.bootPlugins||[]).push(setup);
  if(window.iitcLoaded) setup();
}
if(typeof window==='undefined' && typeof module!=='undefined') module.exports=droneNavigator({});
else {
  const script=document.createElement('script');
  let fileName='';
  try {
    const source=new URL(document.currentScript?.src);
    if(source.hostname==='plugin.iitcm.localhost') fileName=decodeURIComponent(source.pathname.split('/').pop());
  } catch {}
  script.textContent='('+droneNavigator.toString()+')('+JSON.stringify({fileName,script:{name:'Drone Navigator',version:'0.1.0.19',description:'Drohnenrouten für IITC'}})+');';
  (document.head||document.documentElement).appendChild(script);
  script.remove();
}
