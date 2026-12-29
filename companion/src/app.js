import {createElement,Film,SlidersHorizontal,Network,ListOrdered,Sigma,ArrowUpRight,ArrowRight,ArrowLeft,
 RotateCcw,Maximize2,Minimize2,BookOpen,SkipBack,SkipForward,Play,Pause,ChevronDown,Info,X,Dices,Equal,Orbit} from 'lucide'
import {clamp,branch} from './model.js'
import {drawing} from './ink.js'
import {apparatus,drawMark,device} from './apparatus.js'
import {sphere} from './states.js'
import {square,tree} from './tree.js'
import {climb,climbPose} from './climb.js'
import {benchPlot,halves,compare,scaleChart,signPlot,frontier,near} from './comparison.js'
import {mystery,fullDevice,replay,sweepCount} from './sequence.js'
import {fold,area} from './paths.js'
import {tabs,chapters,shortChapters,epilogue,info,film as main,at as findScene} from './story.js'
import {labState,selectCue,labEntry,legend,change} from './lab.js'
import {prose,tex,panel} from './panels.js'
import {setupTheory} from './theory.js'
import {signStory,signMode,storyPoint,signLostAt} from './epilogue.js'

const $=id=>document.getElementById(id)
const icons={Film,SlidersHorizontal,Network,ListOrdered,Sigma,ArrowUpRight,ArrowRight,ArrowLeft,
 RotateCcw,Maximize2,Minimize2,BookOpen,SkipBack,SkipForward,Play,Pause,ChevronDown,Info,X,Dices,Equal,Orbit}
function svg(name){
 const v=createElement(icons[name])
 v.setAttribute('class','lucide lucide-'+name.replace(/([a-z])([A-Z])/g,'$1-$2').toLowerCase())
 v.setAttribute('aria-hidden',true)
 return v
}
function iconButton(id,name,label){
 let el=$(id)
 el.setAttribute('aria-label',label)
 el.replaceChildren(svg(name))
}
let paperURL,theory,showingTheory=false
function decorate(parent){
 for(const el of parent.querySelectorAll('[data-ic]')){
  const v=svg(el.dataset.ic)
  if(el.tagName==='I')el.replaceWith(v)
  else {el.replaceChildren(v);delete el.dataset.ic}
 }
 for(const el of parent.querySelectorAll('[data-pdf]')){
  if(!paperURL){
   let bytes=Uint8Array.from(atob($('paper-data').textContent.trim()),c=>c.charCodeAt(0))
   paperURL=URL.createObjectURL(new Blob([bytes],{type:'application/pdf'}))
  }
  el.href=paperURL+'#page='+el.dataset.pdf
  el.target='_blank';el.rel='noopener'
 }
}
const canvas=$('scene'),modal=$('drawer')
const climbScene=main.find(v=>v.view==='climb')
const scenes={climb,path:replay,fold,area,mystery,apparatus:fullDevice,bench:benchPlot,halves,sphere,square,tree,compare,chart:scaleChart,goal:compare,loss:signPlot,frontier}
let g,entry,state=labState(),yaw=-.49,pitch=.345,lab=false,running=false,t=0,wasLab=false,labAt=-1
let timeStamp=0,frame=0,drag=null,focus=false
const reduced=matchMedia('(prefers-reduced-motion: reduce)')
const clock=x=>Math.floor(x/60)+':'+('0'+Math.floor(x%60)).slice(-2)
let film=main,length=main.at(-1).end,starts=[],returnTime=0,freeze=false
const at=time=>findScene(time,film)
function track(seq){
 film=seq;length=seq.at(-1).end;labAt=-1
 starts=(seq===main?chapters.map((_,i)=>seq.find(x=>x.chapter===i).start):seq.map(x=>x.start)).concat(length)
 $('scrub').max=length
 $('rail').innerHTML=starts.slice(1).map((v,i)=>'<i style="flex:'+(v-starts[i])+'"></i>').join('')
 $('sections').replaceChildren()
}
function bonus(){
 leaveTheory()
 if(state.drawing)finishRun()
 if(film===main)returnTime=t
 pause();lab=false;freeze=false;track(epilogue);t=0;render();togglePlay()
}
function mainFilm(){
 clearEpilogueLink()
 pause();lab=false;freeze=false;track(main);t=returnTime;render()
}
const part=(x,i)=>clamp(0,(x-starts[i])/(starts[i+1]-starts[i]),1)
function progress(){
 $('scrub').value=t
 $('elapsed').textContent=clock(t)+' / '+clock(length)
 $('scrub').setAttribute('aria-valuetext',clock(t)+' · '+at(t).title)
 Array.from($('rail').children).forEach((v,i)=>v.style.setProperty('--fill',part(t,i)*100+'%'))
 $('prev').disabled=t===0
 $('next').disabled=t===length
}
function controls(){
 const replay=t>=length
 const icon=running?'Pause':replay?'RotateCcw':'Play'
 const txt=running?'Pause':replay?'Replay':'Play'
 if($('play').getAttribute('aria-label')!==txt||!$('play').childElementCount)iconButton('play',icon,txt)
}
function clearEpilogueLink(){
 if(location.hash==='#missing-sign')history.replaceState(null,'',location.href.split('#')[0])
}
function paint(){
 if(!entry)return
 g=drawing(canvas)
 if(!g)return
 const time=lab?runProgress*3.5:t-entry.start
 const p={...entry.props,lab,time,yaw,pitch,progress:lab?runProgress:time/entry.duration,running:(running||freeze&&!lab||state.drawing)&&!reduced.matches}
 p.index??=0
 if(!lab&&p.letters){
   const step=branch(p.n,p.letters)[p.index]
   p.letter=step.letter;p.state=step.next;p.pre=step.pre
 }
 if((entry.view==='climb'||p.sweep)&&!lab&&time>0&&!reduced.matches)p.running=true
 p.from=lab?null:film[entry.i-1]?.view
 if(film===epilogue&&!lab){
   p.running=!reduced.matches&&(running||freeze||time>0)
   if(p.cue==='erase'){
    const lost=signMode(p)
    for(const el of $('underplot').querySelectorAll('[data-report]')){
     const on=String((el.dataset.report==='letter')===lost)
     if(el.getAttribute('aria-pressed')!==on)el.setAttribute('aria-pressed',on)
    }
    const summary=lost?entry.caption:'With the first sign available, matching and opposite readings point to different orders.'
    if($('caption').textContent!==summary){
     $('caption').textContent=summary
     canvas.setAttribute('aria-label',summary+(lost?' Accuracy 50%.':' Accuracy 97.4%.'))
    }
   }
   signStory(g,p)
 }else scenes[entry.view](g,p)
 if(!lab){
   const eq=$('formula'),step=p.running?p.progress:1
   const withheld=film===epilogue&&p.cue==='erase'
   eq.classList.toggle('anticipated',withheld?!signMode(p)&&running:step<.08)
   if(entry.view==='area'&&p.stage===2){
     for(const [i,node] of Array.from(eq.querySelectorAll('.math-part')).entries())node.classList.toggle('latent',step<[.08,.21,.44][i])
   }
   $('note').classList.toggle('anticipated',withheld?!signMode(p)&&running:step<.215)
 }
}
function syncSections(active){
 let nav=$('sections')
 if(!nav.childElementCount||wasLab!==lab){
  const bonusNames=['Two calls','Pairing','Sign loss','Backup']
  const names=lab?tabs:film===main?chapters:bonusNames
  nav.innerHTML=(film===epilogue&&!lab?'<button data-main="true"><i data-ic="ArrowLeft"></i>Film</button>':'')+names.map((name,i)=>'<button data-section="'+i+'"><b>0'+(i+1)+'</b>'+(!lab&&film===main?'<span class="wide">'+name+'</span><span class="compact">'+shortChapters[i]+'</span>':name)+'</button>').join('')
  decorate(nav)
  nav.setAttribute('aria-label',lab?'Experiment views':'Chapters')
  wasLab=lab
 }
 for(const [i,el] of Array.from(nav.children).entries()){
   if(active===Number(el.dataset.section))el.setAttribute('aria-current','step')
   else el.removeAttribute('aria-current')
 }
 for(const el of $('modes').children)el.setAttribute('aria-pressed',el.dataset.mode===(lab?'explore':'watch'))
}
function sizing(){
 const eq=$('formula').querySelector('.katex-display')
 if(eq){
  eq.style.fontSize=''
  if(eq.scrollWidth>eq.clientWidth+2&&eq.clientWidth)eq.style.fontSize=(eq.clientWidth/eq.scrollWidth*.99)+'em'
 }
 paint()
}
// Preserve controls during drag, including the browser's active range thumb.
function reconcile(node,markup){
 if(node.dataset.last===markup)return
 node.dataset.last=markup
 const next=document.createElement('div')
 next.innerHTML=markup
 decorate(next)
 const old=[...node.children],size=next.childElementCount
 ;[...next.children].forEach((el,i)=>{
  const current=old[i]
  if(!current)node.append(el)
  else if(current.isEqualNode(el))return
  else if(el.matches('.group')&&current.matches('.group')&&el.lastElementChild.id===current.lastElementChild.id){
    const from=el.lastElementChild,to=current.lastElementChild
    current.firstElementChild.replaceWith(el.firstElementChild)
    for(const a of from.attributes)to.setAttribute(a.name,a.value)
    to.value=from.value
  }else current.replaceWith(el)
 })
 old.slice(size).forEach(el=>el.remove())
}
function render(){
 entry=lab?labEntry(state):at(t)
 const {kind,title,formula,copy,note,caption,view,props}=entry
 document.body.classList.toggle('lab',lab)
 $('floatlabel').hidden=$('tips').hidden=true
 $('transport').hidden=lab
 syncSections(lab?state.tab:film===epilogue?entry.i:entry.chapter)
 const [topic,ref,page]=info[kind]
 $('topic').textContent=topic
 $('reference').dataset.pdf=page
 $('reference').innerHTML=ref+'<i data-ic="ArrowUpRight"></i>'
 $('headline').textContent=title
 $('mobile-title').textContent=title
 $('copy').innerHTML=prose(copy)
 const terms=entry.i===15&&!lab&&film===main?['\\frac1{257}','\\times\\frac1{255}','=\\frac1{65\\,535}']:entry.i===16&&!lab&&film===main?['Z_{n+1}=','\\frac{Z_n}{1+2Z_n}','\\times Z_n']:null
 $('formula').innerHTML=terms?terms.map(x=>'<span class="math-part">'+tex('\\displaystyle '+x,false)+'</span>').join(''):tex(formula)
 $('note').innerHTML=prose(note)
 $('caption').textContent=caption
 canvas.setAttribute('aria-label',title+'. '+caption)
 canvas.classList.toggle('drag',view==='sphere')
 canvas.tabIndex=view==='sphere'?0:-1
 $('recenter').hidden=view!=='sphere'&&view!=='climb'&&!(view==='halves'&&!lab)
 $('recenter').setAttribute('aria-label',view==='sphere'?'Reset view':'Replay graph')
 $('keys').innerHTML=film===epilogue&&!lab&&props.cue==='report'?legend('apparatus',props):legend(view,props)
 reconcile($('controls'),entry.ctrl||'')
 let under=entry.under||''
 if(!lab&&film===main&&(entry.i===7||entry.i===8)){
   under='<div class="options phase" role="group" aria-label="Coherence during BAA">'+['Keep phase','Erase phase'].map((label,i)=>'<button data-phase="'+(i+7)+'" aria-pressed="'+(entry.i===i+7)+'">'+label+'</button>').join('')+'</div>'
 }
 if(!lab&&props.finale)under='<button data-bonus class="act on"><i data-ic="Film"></i>Epilogue · The missing sign</button>'
 if(lab&&state.tab===4)under+=' <button class="act" data-bonus><i data-ic="Film"></i>Epilogue</button>'
 if(!lab&&film===epilogue&&props.cue==='erase'){
   under='<div class="options phase" role="group" aria-label="Final detector report"><button data-report="full">Full report</button><button data-report="letter">Agreement bit only</button></div>'
 }
 if(!lab&&film===epilogue&&entry===epilogue.at(-1))under='<button data-main class="act"><i data-ic="ArrowLeft"></i>Return to the main film</button>'
 reconcile($('underplot'),under)
 if(running&&!reduced.matches)$('article').animate([{opacity:.3,transform:'translateY(4px)'},{opacity:1,transform:'none'}],{duration:350})
 $('jump').innerHTML=lab?'<i data-ic="ArrowLeft"></i>Return to film':'Explore this step<i data-ic="ArrowRight"></i>'
 decorate($('article'));decorate($('jump'))
 progress();controls()
 sizing()
}
function seek(x){
 if(!running)freeze=false
 t=clamp(0,x,length)
 if(t===length)pause()
 if(!lab&&entry!==at(t))render()
 else {paint();progress();controls()}
}
function pause(){
 if(running)freeze=true
 running=false;cancelAnimationFrame(frame);controls()
}
function tick(stamp){
 if(!running)return
 const dt=Math.min(.2,(stamp-timeStamp)/1000)
 timeStamp=stamp
 seek(t+dt*+$('rate').value)
 if(running)frame=requestAnimationFrame(tick)
}
function togglePlay(){
 if(running){pause();return}
 if(t>=length)seek(0)
 running=true;controls()
 timeStamp=performance.now()
 frame=requestAnimationFrame(tick)
}
function openTheory(){
 if(showingTheory)return
 if(state.drawing)finishRun()
 pause()
 if(focus)expand()
 showingTheory=true
 $('sections').hidden=$('workspace').hidden=true
 for(const b of $('modes').children)b.setAttribute('aria-pressed',b.dataset.mode==='theory')
 theory.show()
 scrollTo(0,0)
}
function leaveTheory(){
 if(!showingTheory)return
 showingTheory=false
 theory.hide()
 $('sections').hidden=$('workspace').hidden=false
 if(location.hash==='#regimes')history.replaceState(null,'',location.href.split('#')[0])
 render()
 scrollTo(0,0)
}
function go(b){
 leaveTheory()
 if(state.drawing)finishRun()
 if(lab===b)return
 pause()
 const timed=(entry.props.sweep||entry.view==='climb')&&(freeze||t>entry.start)&&!reduced.matches
 if(b&&(film===epilogue||labAt!==entry.i||timed)){
   selectCue(state,entry);labAt=entry.i
   if(film===epilogue){
     const p={...entry.props,time:t-entry.start,running:!reduced.matches&&(freeze||t>entry.start)}
     state.hiddenSign=signMode(p)
     if(entry.props.cue==='insurance')state.backup=storyPoint(p)[0]
   }
   if(entry.view==='climb'&&timed){
     change(state,'n',Math.max(1,climbPose((t-entry.start)/entry.duration).active))
   }
   if(entry.props.sweep&&timed){
    const n=sweepCount({...entry.props,progress:(t-entry.start)/entry.duration,running:true})
    change(state,'n',n);state.index=0
   }
 }
 lab=b
 render()
}
function home(){
 clearEpilogueLink()
 if(location.hash==='#memory')history.replaceState(null,'',location.href.split('#')[0])
 leaveTheory()
 if(state.drawing)finishRun()
 pause();resetCamera()
 track(main);state=labState();lab=false;labAt=-1;t=0;freeze=false;render()
}
function changeStep(direction){
 seek(film[at(t).i+direction]?.start??(direction>0?length:0))
}
function resetCamera(){yaw=-.49;pitch=.345;paint()}
function replayGraph(){
 leaveTheory()
 if(film!==main)track(main)
 pause();lab=false;labAt=-1;freeze=false
 t=climbScene.start
 render()
 if(!reduced.matches)togglePlay()
}
function recenter(){
 if(entry.view==='climb'||entry.view==='halves')replayGraph()
 else resetCamera()
}
function expand(){
 focus=!focus
 document.body.classList.toggle('focus',focus)
 iconButton('expand',focus?'Minimize2':'Maximize2',focus?'Restore layout':'Expand figure')
 scrollTo(0,0);sizing()
}
function openPanel(which,target=entry){
 if(state.drawing)finishRun()
 pause()
 const [title,body]=panel(which,target)
 $('drawer-title').textContent=title
 $('drawer-text').innerHTML=body
 if($('credits'))$('credits').textContent=$('notices').textContent.replaceAll('&lt;','<')
 decorate($('drawer-text'))
 modal.showModal()
 modal.scrollTop=0
}
const commands={home,expand,recenter,prev:()=>changeStep(-1),next:()=>changeStep(1),play:togglePlay,reset:()=>{pause();seek(0)},jump:()=>go(!lab),close:()=>modal.close()}
let runFrame=0,runProgress=1
function finishRun(){
 cancelAnimationFrame(runFrame)
 state.drawing=false;state.index=state.n-1;runProgress=1;render()
}
function playShot(){
 change(state,'draw')
 if(reduced.matches){finishRun();return}
 state.drawing=true;state.index=0;runProgress=0;render()
 const duration=state.n<=4?1250:850
 const start=performance.now()
 function advance(now){
  const progress=(now-start)/duration
  if(progress>=state.n){finishRun();return}
  runProgress=progress%1
  if(Math.floor(progress)!==state.index){
    state.index=Math.floor(progress)
    render()
  }else paint()
  runFrame=requestAnimationFrame(advance)
 }
 runFrame=requestAnimationFrame(advance)
}
function update(k,v){
 if(state.drawing)finishRun()
 if(k==='draw'){playShot();return}
 if(k==='finish')return
 const active=document.activeElement,keep=active?.matches('button[data-key]')&&active.dataset.key===k
 change(state,k,v)
 render()
 if(keep&&!active.isConnected)document.querySelector('button[data-key="'+k+'"]'+(v?'[data-val="'+v+'"]':''))?.focus({preventScroll:true})
}
document.addEventListener('click',e=>{
 const el=e.target.closest('button,a')
 if(!el)return
 $('tips').hidden=true
 const d=el.dataset
 if(d.phase){pause();seek(main[Number(d.phase)].start);document.querySelector('button[data-phase="'+d.phase+'"]').focus({preventScroll:true})}
 else if(d.report){
   pause()
   seek(entry.start+signLostAt+(d.report==='full'?-2:2))
   el.focus({preventScroll:true})
 }
 else if(d.bonus!==undefined)bonus()
 else if(d.main!==undefined)mainFilm()
 else if(d.open)openPanel(d.open)
 else if(d.mode==='theory')openTheory()
 else if(d.mode)go(d.mode==='explore')
 else if(d.pdf)pause()
 else if(d.section!==undefined){
   if(lab)update('tab',+d.section)
   else seek(starts[+d.section])
 }else if(d.key)update(d.key,d.val)
 else if(Object.hasOwn(commands,el.id))commands[el.id]()
})
document.addEventListener('input',e=>{
 const el=e.target
 if(el.id==='scrub'){pause();seek(+el.value)}
 else if(el.dataset.range)update(el.dataset.range,+el.value)
})
$('scrub').addEventListener('pointerdown',pause)
modal.addEventListener('click',e=>{if(e.target===modal&&e.clientX<modal.getBoundingClientRect().left)modal.close()})
document.addEventListener('keydown',e=>{
 if(modal.open||e.metaKey||e.altKey||e.ctrlKey)return
 if(showingTheory){if(e.key==='Escape')leaveTheory();return}
 if(e.key==='Escape'&&focus){expand();return}
 if(e.target.matches('input,select,textarea'))return
 const d={ArrowDown:[0,-1],ArrowUp:[0,1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key]
 if(e.target===canvas&&d&&entry.view==='sphere'){
  e.preventDefault();pause();yaw+=d[0]*.13;pitch=clamp(-1.32,pitch+d[1]*.13,1.32);paint();return
 }
 if(lab)return
 if(e.code==='Space'&&!e.target.closest('button,a')){e.preventDefault();togglePlay()}
 if(d&&d[0]){e.preventDefault();changeStep(d[0])}
})
document.addEventListener('visibilitychange',()=>{if(document.hidden)pause()})
function hover(e){
 const r=canvas.getBoundingClientRect(),x=e.clientX-r.left,y=e.clientY-r.top
 const pt=g.hits.filter(p=>x>=p.x&&x<=p.x+p.w&&y>=p.y&&y<=p.y+p.h).sort((a,b)=>Math.abs(a.y+a.h/2-y)-Math.abs(b.y+b.h/2-y))[0]
 if(pt?.act?.cut){
   const {L,R}=pt.act
   const cut=clamp(740,Math.round(650+500*((x-g.left)/g.f-L)/(R-L)),1070)
   return {x,y,hit:{desc:'Pass with at most '+cut+' errors',act:{cut}}}
 }
 if(pt?.act?.curve){
   const {a,R}=pt.act
   const [value,p]=near(50+36*((x-g.left)/g.f-a)/(R-a))
   return {x,y,hit:{desc:(+value.toFixed(3))+'% backup\n'+p.toFixed(5)+'% error',act:{backup:value}}}
 }
 return {x,y,hit:pt}
}
function interact(act){
 if(state.drawing)finishRun()
 if(!act)return
 if(act==='detector'){openPanel('derivation');return}
 if(!lab)go(true)
 if(act==='states'||act==='sphere'){state.tab=1;state.states=act==='sphere'?'sphere':'path'}
 else if(act.budget){state.tab=3;state.metric='halves';change(state,'n',act.budget)}
 else if(act.prefix){change(state,'path',act.prefix)}
 else if(act.call!==undefined)change(state,'index',act.call)
 else if(act==='tree'){state.tab=2;state.history='tree'}
 else if(act.cut)change(state,'cut',act.cut)
 else if(act.n)change(state,'n',act.n)
 else if(act.path)change(state,'path',act.path)
 else if(act.backup)state.backup=act.backup
 render()
}
canvas.addEventListener('pointerdown',e=>{
 if(entry.view==='sphere'||(entry.view==='frontier'||entry.view==='bench')&&lab){
   if(!lab)pause()
   canvas.setPointerCapture(e.pointerId)
   drag={x:e.clientX,y:e.clientY,yaw,pitch}
 }
})
canvas.addEventListener('pointermove',e=>{
 if(!g)return
 if(drag&&entry.view==='sphere'){
   yaw=drag.yaw+(e.clientX-drag.x)*.009
   pitch=clamp(-1.32,drag.pitch+(e.clientY-drag.y)*.009,1.32)
   paint();return
 }
 const {x,y,hit}=hover(e),tip=$('floatlabel')
 canvas.classList.toggle('press',!!hit?.act)
 if(drag&&(hit?.act?.backup||hit?.act?.cut)){interact(hit.act);return}
 tip.hidden=!hit?.desc||e.pointerType==='touch'
 if(tip.hidden)return
 tip.textContent=hit.desc
 tip.style.left=clamp(1,x+10,canvas.clientWidth-tip.offsetWidth-2)+'px'
 tip.style.top=(y>tip.offsetHeight+13?y-tip.offsetHeight-12:y+14)+'px'
})
canvas.addEventListener('lostpointercapture',()=>drag=null)
canvas.addEventListener('pointerleave',()=>$('floatlabel').hidden=true)
canvas.addEventListener('click',e=>{if(g&&entry.view!=='sphere')interact(hover(e).hit?.act)})
$('scrub').addEventListener('pointermove',e=>{
 const r=$('scrub').getBoundingClientRect(),x=e.clientX-r.left
 const pt=length*clamp(0,(x-7)/(r.width-14),1),tip=$('hint')
 tip.textContent=clock(pt)+'  '+at(pt).title
 tip.hidden=false
 tip.style.left=clamp(0,x-tip.offsetWidth/2,r.width-tip.offsetWidth)+'px'
})
$('scrub').addEventListener('pointerleave',()=>$('hint').hidden=true)
document.addEventListener('pointerover',e=>{
 const tip=$('tips'),el=e.target.closest('button[aria-label],.speed')
 tip.hidden=true
 if(!el||modal.open||e.pointerType==='touch'||el.id==='home')return
 const r=el.getBoundingClientRect()
 tip.textContent=el.getAttribute('aria-label')||'Playback speed'
 tip.hidden=false
 tip.style.left=clamp(4,r.left+r.width/2-tip.offsetWidth/2,innerWidth-tip.offsetWidth-4)+'px'
 tip.style.top=(r.top>60?r.top-tip.offsetHeight-6:r.bottom+6)+'px'
})
document.addEventListener('pointerout',e=>{if(!e.relatedTarget)$('tips').hidden=true})
function init(){
 decorate(document)
 theory=setupTheory({decorate,close:leaveTheory,read:kind=>openPanel('derivation',{kind})})
 drawMark($('mark'))
 track(main)
 render()
 new ResizeObserver(sizing).observe(canvas)
 document.fonts.ready.then(sizing)
 device.decode().then(paint)
 function route(){
   if(location.hash==='#missing-sign')bonus()
   else if(location.hash==='#memory'){
     leaveTheory()
     if(state.drawing)finishRun()
     pause();lab=false;freeze=false
     track(main)
     const pair=main.find(f=>f.view==='path'&&f.props.index===1)
     t=pair.start+pair.duration*.65
     render()
   }
   else if(location.hash==='#regimes')openTheory()
   else if(['#halvings','#reduction'].includes(location.hash))replayGraph()
   else leaveTheory()
 }
 route()
 window.addEventListener('hashchange',route)
}
init()
