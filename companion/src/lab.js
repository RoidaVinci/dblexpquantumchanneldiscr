import {memoryTrace,factor,MAX_N,bench,tails,clamp,branch,Z,error,optimal,counts,floor,trial,readReset,bias,interrupt} from './model.js'
import {percent,sci,lower,compact,superscript,red,blue,ink,orange,violet,muted} from './ink.js'
import {points,near} from './comparison.js'
import {tabs} from './story.js'
export function labState(){
 return {tab:0,states:'path',dephase:false,merge:true,stage:2,n:3,cut:880,index:0,letters:'BAA',signs:'+++',history:'tree',metric:'chart',halvingView:'climb',signView:'loss',
  scale:1,goal:100,read:false,backup:80,hiddenSign:false,shot:null,inspect:false,axis:'X',after:1}
}
const viewTab={mystery:0,path:1,area:2,fold:2,apparatus:0,sphere:1,tree:2,square:2,climb:3,halves:3,chart:3,compare:3,goal:3,loss:4,frontier:4}
export function selectCue(s,entry){
 const {props,view}=entry
 s.tab=viewTab[view]
 s.shot=null
 s.inspect=false
 s.letters=props.letters??'B'
 s.signs=(props.signs??'+'.repeat(props.n)).replaceAll('−','-')
 s.index=props.index??0
 if(props.sign==='−')s.signs=replace(s.signs,s.index,'-')
 setCount(s,props.n)
 s.dephase=!!props.dephase;s.after=1;s.merge=!!props.fold;s.stage=props.stage??2
 if(s.tab===1)s.states=view
 if(s.tab===2)s.history=view
 if(s.tab===3)s.metric=view==='climb'?'halves':view
 if(view==='climb'||view==='halves')s.halvingView=view
 if(s.tab===4)s.signView=view
 for(const key of ['scale','goal','backup','hiddenSign'])s[key]=props[key]??labState()[key]
}
const replace=(str,i,v)=>str.slice(0,i)+v+str.slice(i+1)
export function setCount(s,n){
 s.n=clamp(1,n,MAX_N)
 s.index=Math.min(s.n-1,s.index)
 s.letters=s.letters.slice(0,s.n).padEnd(s.n,'A')
 s.signs=s.signs.slice(0,s.n).padEnd(s.n,'+')
 s.shot=null
 s.after=clamp(1,s.after,Math.max(1,s.n-1))
 if(n===1)s.inspect=false
}
export function change(s,key,v){
 switch(key){
  case 'n':setCount(s,+v);break
  case 'tab':s.tab=+v;if(s.tab===2&&s.history==='area'&&s.n===1)setCount(s,2);break
  case 'states':s.states=v;break
  case 'stage':s.stage=+v;break
  case 'merge':s.merge=!s.merge;break
  case 'dephase':s.dephase=!s.dephase;s.shot=null;break
  case 'example':s.n=3;s.index=2;s.letters='BAA';s.signs='+-+';s.after=1;s.shot=null;break
  case 'index':s.index=+v;break
  case 'after':s.after=+v;break
  case 'scale':s.scale=+v;break
  case 'goal':s.goal=+v;break
  case 'cut':s.cut=clamp(740,+v,1070);break
  case 'backup':s.backup=points[+v][0];break
  case 'history':if(v==='area'&&s.n<2)setCount(s,2);s.history=v;break
  case 'halvingView':case 'signView':case 'metric':case 'axis':s[key]=v;break
  case 'hiddenSign':case 'read':case 'inspect':s[key]=!s[key];break
  case 'letter':s.letters=replace(s.letters,s.index,v);s.shot=null;break
  case 'sign':s.signs=replace(s.signs,s.index,v);s.shot=null;break
  case 'draw':{
    s.dephase=false
    const t=trial(s.n)
    s.letters=t.letters;s.signs=t.signs;s.index=s.n-1;s.shot=t;break
  }
  case 'allA':s.letters='A'.repeat(s.n);s.index=s.n-1;s.shot=null;break
  case 'path':s.letters=v+s.letters.slice(v.length);s.index=v.length-1;s.shot=null;break
 }
}
const icon=n=>'<i data-ic="'+n+'"></i>'
const btn=(k,l,ic='',v='',cl='')=>'<button class="act '+cl+'" data-key="'+k+'" data-val="'+v+'">'+(ic?icon(ic):'')+l+'</button>'
const opts=(k,l,selected,choices)=>'<div class="options" role="group" aria-label="'+l+'">'+choices.map(([v,label])=>'<button data-key="'+k+'" data-val="'+v+'" aria-pressed="'+(v===selected)+'">'+label+'</button>').join('')+'</div>'
const toggle=(s,key,name)=>'<button role="switch" class="toggle" data-key="'+key+'" aria-checked="'+s[key]+'"><span>'+name+'</span><i></i></button>'
const range=(name,k,x,a,b,val)=>'<div class="group"><div class="row"><label for="range-'+k+'">'+name+'</label><output for="range-'+k+'">'+val+'</output></div><input id="range-'+k+'" type="range" min="'+a+'" max="'+b+'" value="'+x+'" data-range="'+k+'" step="1" aria-valuetext="'+val+'" style="--value:'+100*(x-a)/Math.max(1,b-a)+'%"></div>'
const metrics=(...rows)=>'<div class="metrics">'+rows.map(([l,v,c])=>'<div><span>'+l+'</span><b class="'+(c??'')+'">'+v+'</b></div>').join('')+'</div>'
const prob=x=>x<.001?sci(x):percent(x)
const row=(l,markup)=>'<div class="row"><strong>'+l+'</strong>'+markup+'</div>'
const label=sigma=>sigma===1?'Z first':'X first'
function sequence(s){
 const nums=[...s.letters].map((v,i)=>s.drawing&&i>s.index?'<button disabled><small>'+(i+1)+'</small>·</button>':'<button class="'+(v==='A'?'eq':'neq')+'" aria-label="Call '+(i+1)+', '+(v==='A'?'equal':'opposite')+'" aria-pressed="'+(s.index===i)+'" data-key="index" data-val="'+i+'"><small>'+(i+1)+'</small>'+v+'</button>').join('')
 return '<div class="seq" role="group" aria-label="Call history">'+nums+'</div>'
}
const fired=s=>s.drawing?'Call '+(s.index+1)+' of '+s.n+'. '+(s.letters[s.index]==='A'?'The signs agree.':'The signs differ.'):s.shot?'Sampled run. '+label(s.shot.sigma)+' was hidden. The qubit guessed '+label(s.shot.guess)+'.':''
const watchLegends={
 mystery:[['Spin pair',blue,'point'],['Memory qubit',orange,'point']],
 path:[['Z first',blue],['X first',violet],['Memory',orange,'point']],
 fold:[['All equal',blue],['A disagreement',orange]],
 area:[['Old sequence',orange],['New call',blue],['Both',ink]],
 apparatus:[['Spin pair',blue,'point'],['Memory qubit',orange,'point']],
 sphere:[['Z first',blue],['X first',violet],['Both settings',ink,'point']],
 tree:[['A · Equal',orange],['B · Opposite',blue]],
 square:[['All equal',orange],['A disagreement',blue]],
 compare:[['Parallel',ink],['Classical',blue,'dotted'],['One qubit',orange]],
 climb:[['One qubit',orange],['Parallel & classical limit',blue,'dotted']],
 halves:[['Competing limit',blue],['One qubit',orange]],
 goal:[['Parallel',ink],['Classical',blue],['One qubit',orange]],
 chart:[['One qubit',orange],['Parallel & classical bound',blue,'dotted']],
 loss:[['Z first',blue,'point'],['X first',violet,'point']],
 bench:[['Protected',blue],['Near intact optimum',orange]],
 frontier:[['Optimal tradeoff',blue],['Selected backup',orange,'point']]
}
export function legend(view,p){
 let lines=watchLegends[view]
 if(view==='chart'&&p.read)lines=[...lines,['Read and reset',violet]]
 return lines.map(([t,c,k])=>'<div class="key '+(k||'')+'" style="--c:'+c+'">'+t+'</div>').join('')
}
export function labEntry(s){
 const {n,index,letters,signs,tab}=s,step=branch(n,letters)[index],{letter,c,pre,pair,next}=step
 const sign=signs[index]==='+'?'+':'−',calls=range('Detector calls','n',n,1,MAX_N,n+'')
 const choice=opts('letter','Reading',letter,[['A','A · Equal'],['B','B · Opposite']])
 const seq=sequence(s),toggleLetter=row('Call '+(index+1),choice)
 const sample=s.drawing?btn('finish','Show result','SkipForward','','main'):btn('draw','Sample run','Dices','','main')
 const allA=btn('allA','All equal','Equal')
 const trace=s.dephase?memoryTrace(n,letters,s.after):null
 const visibility=trace&&!trace[index].coherent?0:1
 const common={n,index,letters,letter,sign,signs,pre,state:next,drawing:s.drawing,visibility}
 const hist=s.letters.slice(0,index+1)
 const success=percent(Math.min(1,.5+bias(next)/2))
 const through=metrics(['Chance of '+hist,prob(step.p)],['Best guess after call '+(index+1),success,'teal'])
 if(tab===0){
  const signPair=sign+(letter==='A'?sign:sign==='+'?'−':'+')
  const risk=s.dephase?(s.after<n?interrupt(n,s.after,'Z'):.5):error(n)
  return {view:'apparatus',kind:'detector',props:common,title:'Inside the detector',
   copy:'Each spin alone has no preferred direction. We prepare the pair jointly with the memory and use both signs to correct the qubit.',
   ctrl:calls+toggleLetter+row('First sign',opts('sign','First sign',signs[index],[['+','+'],['-','−']]))+
    metrics(['Printed pair',signPair],['Chance of this pair',prob(next.p/2)],['Error over all runs',prob(risk),'warm'])+
    '<div class="row">'+sample+btn('tab','Qubit state','Orbit','1')+'</div>',
   under:seq,
   caption:fired(s)||'A records matching signs. B records opposite signs. The order stays fixed throughout a run.'}
 }
 if(tab===1){
  const view=opts('states','Memory view',s.states,[['path','Replay'],['sphere','Bloch sphere']])
  const under=seq+view
  if(s.states==='path'){
   const cut=s.dephase?s.after:0
   const current=(trace??memoryTrace(n,letters))[index]
   const m=letters.lastIndexOf('B',index)
   const headline=hist.length>6?'After call '+(index+1):'After '+hist
   const copy=m<0?'No disagreement has occurred. Both orders still give the same memory state.':
    !current.coherent?'Measuring along $Z$ and forgetting the outcome erases the phase. No new disagreement has restored it.':
    s.dephase&&m>=cut?'A later disagreement has restored the phase. The qubit can carry the order again.':
    'The two possible orders leave different phases in the qubit. The signs alone give equal odds.'
   return {view:'path',kind:'phase',props:{...common,dephase:s.dephase,after:s.after},title:headline,
    copy,under,ctrl:calls+toggleLetter+toggle(s,'dephase','Erase the phase after call '+s.after)+
     (s.dephase&&n>2?range('Erase after','after',s.after,1,n-1,'Call '+s.after):'')+
     metrics([hist+' probability',prob(step.p)],['Best guess now',percent(current.accuracy),'warm'])+
     '<div class="row">'+btn('example','BAA example','RotateCcw')+btn('tab','Full tree','Orbit','2')+'</div>',
    caption:'The two arrows are alternative states of one qubit. The record alone gives no clue to the order.'}
  }
  const angle=c<.0001?'cos θ = '+sci(c):(Math.acos(c)*180/Math.PI).toFixed(4)+'°'
  return {view:'sphere',kind:s.dephase?'phase':'memory',props:common,title:'The memory after '+hist,
   copy:s.dephase?'Erasing the phase removes the horizontal separation. A new disagreement can restore it.':'The two arrows are alternative states of a single qubit. A measurement along $X$ gives the best guess at this point.',
   ctrl:calls+toggleLetter+(s.dephase?toggle(s,'dephase','Erase phase after call '+s.after):'')+metrics(['Preparation angle',angle],['P(equal) on this call',prob(pair.A.p)],['P(opposite) on this call',prob(pair.B.p)])+
    '<div class="row">'+sample+allA+'</div>',
   under,caption:fired(s)||'A disagreement sets the phase. Later agreements amplify the separation.'}
 }
 if(tab===2){
  const under=opts('history','Probabilities',s.history,[['tree','Tree'],['fold','Two paths'],['area','Area'],['square','Zoom']])
  if(s.history==='fold')return {view:'fold',kind:'tracks',props:{...common,fold:s.merge?1:0},under,
   title:'What the qubit keeps',
   copy:'After the first disagreement, the two possible states depend only on the number of calls still to come.',
   ctrl:calls+toggle(s,'merge','Merge equivalent states')+toggleLetter+
    metrics([letters+' probability',prob(branch(n,letters).at(-1).p)],['Final accuracy',letters.includes('B')?'100%':'50%','warm'])+
    '<div class="row">'+allA+btn('example','BAA example','RotateCcw')+'</div>',
   caption:'Percentages give the best possible guess from the corrected qubit on each path.'}
  if(s.history==='area'){
   const f=factor(n)
   return {view:'area',kind:'product',props:{...common,stage:s.stage},under,
    title:'A product of probabilities',
    copy:'An agreement on the new first call returns the qubit to its starting state. Then the old sequence runs unchanged.',
    ctrl:range('Total calls','n',n,2,10,n+'')+opts('stage','Construction',s.stage,[[0,'Old sequence'],[1,'Add call'],[2,'Product']])+
     metrics(['Old sequence, all equal',prob(f.previous)],['New first pair equal',prob(f.first)],['All equal',prob(f.total),'warm']),
    caption:'The area of the intersection gives the chance of needing a guess.'}
  }
  if(s.history==='tree')return {view:'tree',kind:'square',props:common,title:'Possible histories',
   copy:'Every fork gives two outcomes. At the end, any history with a B gives a certain answer. Only all A’s leave a guess.',
   ctrl:calls+toggleLetter+through+'<div class="row">'+sample+allA+'</div>',under:seq+under,
   caption:fired(s)||'The ring marks the current call. Probabilities include both choices of first sign.'}
  return {view:'square',kind:'square',props:common,title:'One unresolved history',
   copy:'For all signs to agree, the first pair must match and every later pair must match as well.',
   formula:'Z_{n+1}=\\frac{Z_n^2}{1+2Z_n}',
   ctrl:calls+metrics([n+' calls, all equal',prob(Z(n))],['Error on a fair guess','50%'],['Average error',prob(error(n)),'warm']),
   under,caption:'The second bar expands the events that follow a first agreement.'}
 }
 if(tab===3)return scaling(s,calls,common)
 return loss(s)
}
function scaling(s,calls,common){
 const {n,scale,goal,metric}=s
 const under=opts('metric','Comparison',metric,[['chart','Error'],['halves','Reduction'],['compare','Strategies'],['goal','Target']])
 if(metric==='halves'){
  const raw=s.halvingView==='climb'
  return {view:s.halvingView,kind:'limits',title:raw?'How much smaller is the error?':'Halve the error again',props:common,under,
   copy:raw?'The reduction factor compares a fair guess with the error of each strategy. A factor of 100 means a hundred times fewer mistakes.':'How many times can we halve a 50% chance of error? The qubit nearly doubles that count at each step.',
   formula:raw?'\\frac{1/2}{P_n^{\\rm protocol}}=2^{2^n}-1':'\\log_2\\!\\left(\\frac{1}{2P}\\right)',
   ctrl:calls+opts('halvingView','Error reduction',s.halvingView,[['climb','Factor'],['halves','Halvings']])+metrics(['One qubit',prob(error(n)),'warm'],['Parallel or classical','≥ '+lower(floor(n)),'teal']),
   caption:raw?'The qubit achieves the orange values. The dashed line bounds every parallel or classical test.':'One mark per halving. The left side is an upper limit, the right side an achieved reduction.'}
 }
 if(metric==='goal'){
  const d=counts(goal)
  return {view:metric,kind:'limits',title:'How many calls?',props:{...common,goal},under,
   copy:'The qubit protocol gives a sufficient budget. The other two budgets are necessary even for the best strategy in each class.',
   ctrl:range('Target error','goal',goal,1,300,'10'+superscript(-goal))+
    metrics(['One qubit, sufficient',d.q,'warm'],['Parallel, at least',d.limited,'teal'],['Classical, at least',d.limited,'teal']),
   caption:'The detector and priors are the same for all three budgets. The controls are ideal.'}
 }
 const ratio=floor(n)/error(n)
 const sep=ratio>1?'The error of either competitor is at least '+(ratio<100?(Math.floor(100*ratio)/100).toFixed(2):lower(ratio))+' times the qubit error.':'At this budget the common bound alone cannot establish an advantage.'
 if(metric==='compare'){
  const can=s.n>=2
  const items=[['One qubit',prob(error(n)),'warm']]
  if(s.inspect&&can)items.push(['After measurement',prob(interrupt(n,s.after,s.axis)),'teal'])
  else items.push(['Read and reset',prob(readReset(n)),'teal'])
  const before=s.inspect&&can
  const intervention=can?toggle(s,'inspect','Measure the memory once'):''
  const where=before?row('Measurement axis',opts('axis','Axis',s.axis,[['X','X'],['Z','Z']]))+(n>2?range('After call','after',s.after,1,n-1,''+s.after):''):''
  return {view:metric,kind:'limits',title:'What survives a measurement?',props:{...common,index:before?s.after-1:n-1,intervention:before?s.after:0},under,
   copy:before?'Read the qubit once, discard the outcome and continue from the measured state. Keep all the same angles.':'A classical alternative reads out a fresh qubit each time. Opposite pairs vote on the detector order. Equal pairs abstain.',
   ctrl:calls+intervention+where+metrics(...items),
   caption:before?'The interruption affects one link. The bottom row gives the uninterrupted benchmark.':'Dotted links carry classical records. Solid links carry the qubit.'}
 }
 return {view:metric,kind:'compare',title:'The cost of losing coherence',props:{...common,scale,read:s.read},under,
  copy:sep,
  ctrl:calls+opts('scale','Vertical axis',scale,[[0,'Error'],[1,'−log₁₀'],[2,'Double log']])+
   toggle(s,'read','Read and reset each time')+
   metrics(['One qubit',prob(error(n)),'warm'],['Parallel or classical','≥ '+lower(floor(n)),'teal'],...(s.read?[['Read and reset',prob(readReset(n))]]:[])),
  caption:scale===0?'Lower is better. Parallel and classical tests must stay above the bound.':'Higher is better. Parallel and classical tests cannot rise above the dashed line.'}
}
function loss(s){
 const under=opts('signView','Sign loss',s.signView,[['loss','Last sign'],['frontier','Backup'],['bench','Trial']])
 const props={n:2,index:1,backup:s.backup,hiddenSign:s.hiddenSign}
 if(s.signView==='bench'){
  const rates=bench.map(b=>tails(b.density,s.cut))
  const fmt=([p,q])=>p<.0001?sci(100*p,3)+'%':q<.0001?'1 − '+sci(q,2):percent(p,4)
  return {view:'bench',kind:'bench',props:{...props,cut:s.cut},under,title:'A test with missing signs',
   copy:'Withhold the last sign independently in one run out of nine on average. Allow a calibrated shift of 0.5 percentage points in each mean error.',
   ctrl:range('Pass with at most','cut',s.cut,740,1070,s.cut+' errors')+
    metrics(['Protected pass rate',fmt(rates[0]),'teal'],['Near optimum pass rate',fmt(rates[1]),'warm'])+
    '<div class="row minor">Conservative predictions at the calibration limits.'+btn('cut','880','RotateCcw','880')+'</div>',
   caption:'The shaded area gives the chance of passing at each calibration limit.'}
 }
 if(s.signView==='frontier'){
  const selected=near(s.backup),[b,e]=selected
  return {view:'frontier',kind:'frontier',props,under,title:'Keeping a backup',
   copy:'Just before the second call, how accurately must an observer be able to guess from everything outside the prepared probe?',
   ctrl:range('Required accuracy','backup',points.indexOf(selected),0,points.length-1,(+b.toFixed(4))+'%')+
    metrics(['Intact error',e.toFixed(5)+'%','warm'],['Increase in error',((e/(100*optimal.e)-1)*100).toFixed(2)+'%','teal']),
   caption:'Each point is a separately optimized two-call design from the paper.'}
 }
 return {view:'loss',kind:'sign',props,under,title:'One missing sign',
  copy:'In the optimal two-call experiment, the first printed sign of the last pair tells us how to read the memory.',
  ctrl:toggle(s,'hiddenSign','Withhold this sign before use')+
   metrics(['Sign alone',s.hiddenSign?'Withheld':'50%'],['Uncorrected qubit alone','50%'],['Best final accuracy',s.hiddenSign?'50%':'97.3997%','warm']),
  caption:s.hiddenSign?'With the sign unavailable, both orders leave the same information.':'The final guess depends on the product of the two signs.'}
}
