import {apparatus} from './apparatus.js'
import {sphereCore,memoryPose} from './states.js'
import {blue,ink,red,orange,rule,muted,violet,bg,sci,mix,smooth,percent,lower} from './ink.js'
import {bias,error,clamp,memoryTrace,initial,setting,outcomes} from './model.js'

export const sweepCount=p=>p.sweep&&p.running?clamp(1,1+Math.floor(p.progress*7.3),6):p.n
const risk=v=>v>=1e-4?percent(v,2):sci(v,2)
function place(g,p,x,y,w,minor=false){
 const k=w/1000,c=g.ctx
 c.save()
 c.translate(x,y);c.scale(k,k)
 apparatus({...g,W:1000,mobile:false},{...p,inset:true,minimal:minor,largeType:g.mobile?27:20,keepSigns:true})
 c.restore()
}
export function mystery(g,p){
 const {W,H,label,mobile,line,circle,hit}=g,n=sweepCount(p)
 const w=mobile?674:850
 const x0=(W-w)/2
 const phase=p.running&&p.sweep?(p.progress*7.3)%1:.068
 const state=outcomes(initial,setting(n-1)).B
 const memory=memoryPose({...p,pre:initial,state,blend:p.running&&p.sweep?smooth(phase,.52,.87):1})
 place(g,{...p,memory,phase:Math.min(.994,phase),letter:'B',lab:false},x0,mobile?30:-13,w)
 hit(x0+.118*w,(mobile?30:-13)+.048*w,.14*w,.19*w,'Each incoming spin has zero polarization.','detector')
 hit(x0+.155*w,(mobile?30:-13)+.26*w,.16*w,.15*w,'One qubit carries the phase from call to call.','states')
 hit(x0+.37*w,(mobile?30:-13)+.07*w,.28*w,.22*w,'The two axes are assigned to the spins at random.','detector')
 const y=mobile?411:435
 line([[26,y],[W-26,y]],rule,1.25)
 const r=W-32,s=mobile?23:20,Y=H-39,dx=mobile?50:68
 label('Detector calls',33,y+26,s,muted,'left',0,510)
 label('Average error',r,y+26,s,muted,'right',0,510)
 for(let i=1;i<=6;i++){
   const x=52+(i-1)*dx
   if(i<6)line([[x,Y],[x+dx,Y]],i<n?orange:rule,2)
   if(i===n)circle(x,Y,27,orange+'18')
   circle(x,Y,i===n?21:17,i===n?orange:bg,i<=n?orange:rule,1.4)
   label(''+i,x,Y,i===n?21:19,i===n?'white':ink,'center',2)
   hit(x-22,Y-24,44,48,i+' call'+(i>1?'s':'')+'  ·  '+risk(error(i)),{budget:i})
 }
 label(risk(error(n)),r,Y,mobile?36:39,red,'right',2,500,mobile?300:420)
}

function strip(g,s,active){
 const {mobile,label,line,rect,hit,W}=g
 const m=mobile?1:1.1,y=mobile?65:59,unit=Math.min(mobile?134:157,(W-100)/s.n)
 for(let j=0;j<s.n;j++){
   const x=W/2+(j-(s.n-1)/2)*unit,letter=s.letters[j],sgn=s.signs?.[j]==='-'||s.signs?.[j]==='−'?'−':'+'
   const other=letter==='A'?sgn:sgn==='+'?'−':'+'
   const c=j<=active?ink:'#a4b2b6'
   if(j!==s.n-1)line([[x+unit*.43,y-1],[x+unit*.57,y-1]],rule,1.6)
   if(j===active)line([[x-unit*.38,y+21],[x+unit*.38,y+21]],orange,2.5)
   label(s.n<=5?'Call '+(j+1):String(j+1),x,y-35,18,j===active?red:muted,'center',0,520)
   if(s.n<=5){
    label(j>active?'· ·':sgn+' '+other,x-13,y,24*m,c,'center',2,500)
    label(j>active?'':letter,x+39,y,21,letter==='A'?ink:blue,'center',0,560)
   }else label(j>active?'·':letter,x,y,23,c,'center',2)
   hit(x-unit*.46,7,unit*.92,82,'Call '+(j+1),{call:j})
 }
}
export function fullDevice(g,p){
  const {W,mobile}=g
  const fraction=p.running&&p.from==='mystery'?smooth(p.time,0,1.1):1
  if(fraction===1)return apparatus(g,p)
  const width=mix(mobile?674:850,mobile?682:1020,fraction)
  place(g,p,(W-width)/2,mix(mobile?30:-13,mobile?82:-5,fraction),width)
}
export function replay(g,p){
 const {W,H,ctx,label,hit,line,rect,circle,arrow,mobile,dim}=g
 const i=p.index||0
 const trace=memoryTrace(p.n,p.letters,p.dephase?(p.after||1):0)
 const row=trace[i],pre=trace[i-1]
 const k=p.running&&p.advance?smooth(p.progress,.14,.46):1
 const phase=p.running&&p.advance?.068+.92*smooth(p.progress,.02,.39):.068
 const strength=p.erase&&p.running?1-smooth(p.progress,.08,.46):0
 const priorVisibility=pre&&!pre.coherent?0:1
 const visibility=p.before?1:mix(priorVisibility,row.coherent?1:p.erase?strength:0,k)
 const handoff=p.running&&p.before?smooth(p.time,0,1.7):1
 const reveal=!p.before&&(!p.advance||!p.running||p.progress>.155)
 dim(smooth(handoff,.62,1),()=>strip(g,p,reveal?i:i-1))
 const w=mobile?350:554,l=mobile?1:3,top=mobile?149:101
 const width=mix(mobile?682:1020,w,handoff)
 const memory=memoryPose({...p,pre:p.before?initial:row.pre,state:p.before?initial:row.next,blend:k,visibility})
 place(g,{...p,memory,phase,unread:!reveal,letter:row.letter,sign:p.signs?.[i]==='−'||p.signs?.[i]==='-'?'−':'+',lab:false},mix((W-width)/2,l,handoff),mix(mobile?82:-5,top,handoff),width,true)
 if(handoff<=.5)return
 ctx.save();ctx.globalAlpha*=smooth(handoff,.5,1)
 const focusX=W*(mobile?.762:.791),focusY=mobile?245:248
 const factor=mobile?.56:.635
 ctx.save()
 ctx.translate(focusX,focusY)
 ctx.scale(factor,factor)
 const rad=sphereCore(g,{memory,compact:true},0,0,208)
 ctx.restore()
 const accuracy=p.before?.5:strength>0?1:k<1?(pre?.accuracy??.5):row.accuracy
 const inFlight=(strength>0&&strength<1)||(k>0&&k<1)
 const dephased=p.dephase&&i+1>=(p.after||1)
 const x1=l+w*.275,y1=top+w*.414
 const x2=focusX-126*factor,y2=focusY+174*factor
 // The two arrows show the two conditional states of a single qubit.
 ctx.beginPath()
 ctx.moveTo(x1,y1)
 ctx.bezierCurveTo(x1+w*.24,y1+64,x2-80,y2+49,x2,y2)
 g.stroke(orange,1.6,[4,5])
 circle(x2,y2,4,orange)
 const head=mobile?21:20
 label('Detector',l+w*.48,mobile?125:110,head,muted,'center',0,510)
 label('Memory',focusX+27,mobile?120:109,head,muted,'left',0,510)
 if(dephased&&strength<.01) {
   const txt=row.coherent?'Phase restored':'Phase erased'
   label(txt,l+w*.5,mobile?372:405,20,row.coherent?blue:red,'center',0,560)
 }
 hit(l+w*.11,top+w*.046,w*.15,w*.2,'Each incoming spin has zero polarization.','detector')
 hit(l+w*.163,top+w*.262,w*.14,w*.14,'The same memory qubit is magnified on the right.','sphere')
 hit(focusX-118,108,240,260,'Candidate states of the corrected memory.','sphere')
 line([[23,418],[W-23,418]],rule,1.3)
 const y=H-48
 for(let j=0;j<=1;j++){
   const x=j*W/2+25,r=(j+1)*W/2-25,pr=j?accuracy:.5,col=j?orange:muted
   label(j?'With the qubit':'Signs alone',x,y-29,mobile?20:21,ink,'left',0,530)
   const v=inFlight&&j?'···':pr>=1-1e-10?'100%':pr<=.5+1e-11?'50%':percent(pr,2)
   label(v,r,y-30,mobile?27:34,j?red:ink,'right',2,500,r-x-152)
   rect(x,y+5,r-x,10,'#e1e9e7','',2)
   rect(x,y+5,(r-x)*(j&&inFlight?.5+Math.abs(Math.sin(rad))*visibility/2:pr),10,col,'',2)
   line([[mix(x,r,.5),y+1],[mix(x,r,.5),y+19]],ink,1.3)
 }
 line([[W/2,442],[W/2,H-16]],rule,1.4)
 ctx.restore()
}
