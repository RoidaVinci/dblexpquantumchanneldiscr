import {drawing,blue,orange,violet,superscript} from './ink.js'
import {classification,names,numberAt,calls} from './regime-model.js'
import {plotErrors,plotCalls,plotRule} from './regime-plots.js'
import {tex,prose} from './panels.js'
const $=id=>document.getElementById(id)
const swatches=[blue,orange,violet]
function legend(n,h,withValues){
 return names.map((name,k)=>{
   const v=numberAt(n,h,k).replace(/\^−(.+)/,(_,e)=>'<sup>−'+e.replaceAll(',','')+'</sup>')
   return '<span class="regime-label" style="--c:'+swatches[k]+'"><span class="key">'+name+'</span>'+(withValues?'<span class="regime-amount">'+v+'</span>':'')+'</span>'
 }).join('')
}
const plots=[plotErrors,plotCalls,plotRule]
const links=['Error curves','Calls to a target','Which regime?']
const intro='Two distinct finite-dimensional memoryless channels are equally likely. With full feedback, the minimum error $P_n$ after $n$ calls follows one of three laws.'
function example(h){
 return 'In the doubly exponential example, successive calls halve the error 1, '+h+', '+h**2+', then '+h**3+' times. The spin detector has height $h=2$.'
}
const displays=[
 ['Exponential decay','-\\log P_n=\\Theta(n)','The error falls exponentially in the number of calls and stays positive at every finite budget.'],
 ['Doubly exponential decay','-\\log P_n=Lh^n+O(n)','Every finite test has positive error. One qubit of memory suffices to attain the leading coefficient $L>0$.'],
 ['Finite certainty','P_N=0\\quad\\text{for some finite }N','An adaptive test can identify the channel with certainty after finitely many calls. The required budget depends on the channel pair.']
]
export function setupTheory({decorate,close,read}){
 const root=$('regimes')
 const s={page:0,n:3,h:2,digits:100,height:2,infinity:false,inside:false}
 const opts=links.map((name,i)=>'<button data-page="'+i+'"><b>0'+(i+1)+'</b>'+name+'</button>').join('')
 root.innerHTML='<nav id="theory-views" aria-label="Classification views">'+opts+'</nav>'+
 '<div class="theory-body"><figure><div class="stageHead"><div id="theory-legend"></div><button id="theory-replay" class="icon" aria-label="Replay figure" data-ic="RotateCcw"></button></div>'+
 '<div id="theory-plot"><canvas id="theory-scene" role="img"></canvas></div><figcaption id="theory-caption"></figcaption></figure>'+
 '<aside><div class="overline"><span>Classification</span><i></i><a data-pdf="2">Theorem 1<i data-ic="ArrowUpRight"></i></a></div>'+
 '<h2 id="theory-title"></h2><div id="theory-copy"></div>'+
 '<div id="theory-math"></div><div id="theory-note"></div>'+
 '<div id="theory-settings"><div class="group"><div class="row"><label for="theory-h">Height <i>h</i></label><output id="theory-h-num" for="theory-h"></output></div>'+
 '<input type="range" id="theory-h" min="2" max="8" step="1" value="2"></div>'+
 '<div id="theory-setting" class="group"><div class="row"><label for="theory-value" id="theory-unit"></label><output for="theory-value" id="theory-selected"></output></div>'+
 '<input type="range" id="theory-value" min="0" max="8" value="3" step="1"></div>'+
 '<div id="theory-conditions" hidden><button role="switch" class="toggle" id="infinite"><span>Infinite height</span><i></i></button>'+
 '<button role="switch" class="toggle" id="in-span"><span>Identity belongs to '+tex("S",false)+'</span><i></i></button>'+
 '<button id="spin-pair" class="act"><i data-ic="RotateCcw"></i>Spin detector</button></div></div>'+
 '<div class="more"><button id="theory-details"><i data-ic="BookOpen"></i><span>Rate formulas</span></button><button id="theory-return">Back<i data-ic="ArrowRight"></i></button></div>'+
 '</aside></div>'
 decorate(root)
 const canvas=$('theory-scene')
 const height=$('theory-h'),slider=$('theory-value'),reduced=matchMedia('(prefers-reduced-motion: reduce)')
 let animation=0,g,selecting=false,progress=1
 function draw(amount=progress){
   if(root.hidden)return
   progress=amount
   g=drawing(canvas)
   if(g)plots[s.page](g,s,amount)
 }
 function replay(){
   cancelAnimationFrame(animation)
   if(reduced.matches)return draw(1)
   const start=performance.now()
   const frame=stamp=>{
     const f=Math.max(0,Math.min(1,(stamp-start)/1350))
     draw(f)
     if(f<1&&!root.hidden)animation=requestAnimationFrame(frame)
   }
   draw(0);animation=requestAnimationFrame(frame)
 }
 function update(play=false){
   cancelAnimationFrame(animation)
   const rule=s.page===2,curves=s.page===0
   canvas.classList.toggle('selectable',curves)
   for(const b of root.querySelectorAll('[data-page]')){
    if(+b.dataset.page===s.page)b.setAttribute('aria-current','page')
    else b.removeAttribute('aria-current')
   }
   $('theory-legend').classList.toggle('with-values',curves)
   $('theory-legend').innerHTML=rule?'<span class="theory-kicker">Decision rule</span>':legend(s.n,s.h,curves)
   height.min=rule?1:2
   height.value=rule?s.height:s.h
   height.disabled=rule&&s.infinity
   const h=height.disabled?Infinity:+height.value
   $('theory-h-num').textContent=h===Infinity?'∞':h
   height.setAttribute('aria-valuetext',h===Infinity?'Infinite':h)
   $('theory-conditions').hidden=!rule
   $('theory-setting').hidden=rule
   slider.max=curves?8:300
   slider.min=curves?0:1
   slider.value=curves?s.n:s.digits
   for(const el of [height,slider])el.style.setProperty('--value',100*(el.value-el.min)/(el.max-el.min)+'%')
   $('theory-unit').textContent=curves?'Channel calls':'Target error'
   $('theory-selected').textContent=curves?s.n:'10'+superscript(-s.digits)
   slider.setAttribute('aria-valuetext',curves?s.n+' calls':'Ten to the power minus '+s.digits)
   $('infinite').setAttribute('aria-checked',s.infinity)
   $('in-span').setAttribute('aria-checked',s.inside)
   $('theory-details').querySelector('span').textContent=rule?'Theorem and height':'Rate formulas'
   const result=classification(h,s.inside)
   const [title,eq,meaning]=displays[result]
   $('theory-title').textContent=rule?title:curves?'Three possible regimes':'How many calls?'
   $('theory-copy').innerHTML=prose(rule?meaning:curves?intro:'What does it cost to reach error $\\epsilon$? For doubly exponential decay, the number of calls grows with the logarithm of a logarithm.')
   $('theory-math').innerHTML=tex(rule?eq:curves?'-\\log P_n=L\\,h^n+O(n)':'n=\\log_h\\log(1/\\epsilon)+O(1)')
   $('theory-note').innerHTML=prose(rule?(s.inside?'The identity condition forces ordinary exponential decay for every height.':h===1?'Height one already forces ordinary exponential decay.':h===2?'The spin detector in the film has $h=2$ and $I\\notin S$.':h===Infinity?'A nonzero space of inputs survives every step of the height calculation.':('Here the asymptotic base is '+h+'.')):curves?example(h):'All three examples start at 50% error and reach 25% in one call. Only the one that reaches zero has a fixed upper limit on the calls needed.')
   $('theory-caption').textContent=rule?'Height and the identity test together determine the error regime.':curves?'Illustrative errors after '+s.n+' call'+(s.n===1?'':'s')+'. Only finite certainty reaches zero.':'Illustrative call budgets. Each example begins with a fair guess.'
   canvas.setAttribute('aria-label',rule?title:curves?names.map((name,i)=>name+' after '+s.n+' calls, '+numberAt(s.n,h,i)).join('. '):names.map((name,i)=>name+', '+calls(s.digits,h)[i]+' calls').join('. '))
   if(play)replay()
   else draw(1)
 }
 function choose(page){
   if(page===2&&s.page!==2){s.height=s.h;s.infinity=false;s.inside=false}
   if(s.page===2&&page!==2&&s.height>=2&&!s.infinity)s.h=s.height
   s.page=page
   update(true)
 }
 root.addEventListener('click',e=>{
   const button=e.target.closest('button')
   if(!button)return
   if(button.dataset.page!==undefined)choose(+button.dataset.page)
   if(button.id==='theory-return')close()
   if(button.id==='theory-details')read(s.page===2?'classification':'curves')
   if(button.id==='theory-replay')replay()
   if(button.id==='in-span'){s.inside=!s.inside;update(true)}
   if(button.id==='infinite'){s.infinity=!s.infinity;update(true)}
   if(button.id==='spin-pair'){s.height=2;s.inside=false;s.infinity=false;update(true)}
 })
 height.addEventListener('input',()=>{
   if(s.page===2)s.height=+height.value
   else s.h=+height.value
   update()
 })
 slider.addEventListener('input',()=>{
   if(s.page===0)s.n=+slider.value
   else s.digits=+slider.value
   update()
 })
 function pick(e){
   if(s.page!==0||!g)return
   const px=e.clientX-canvas.getBoundingClientRect().left
   const mark=g.hits.find(k=>k.x<=px&&k.x+k.w>=px)
   if(mark&&s.n!==mark.act){s.n=mark.act;update()}
 }
 canvas.addEventListener('pointerdown',e=>{
   if(s.page!==0)return
   selecting=true
   canvas.setPointerCapture(e.pointerId)
   pick(e)
 })
 canvas.addEventListener('pointermove',e=>{if(selecting)pick(e)})
 canvas.addEventListener('lostpointercapture',()=>selecting=false)
 new ResizeObserver(()=>draw()).observe(canvas)
 document.fonts.ready.then(()=>draw())
 return {
   show(){root.hidden=false;update(true)},
   hide(){cancelAnimationFrame(animation);root.hidden=true}
 }
}
