import {ink,muted,red,orange,blue,violet,rule,bg,mix,smooth,superscript} from './ink.js'
import {errors,calls,names,classification} from './regime-model.js'
const colors=[blue,orange,violet],textColors=[blue,red,violet]
function dot(g,k,x,y,s=6){
 const col=colors[k]
 if(k===0)g.rect(x-s,y-s,2*s,2*s,col,bg,1,1.6)
 else if(k===1)g.circle(x,y,s+1,col,bg,1.7)
 else {
   const c=g.ctx
   c.save();c.translate(x,y);c.rotate(Math.PI/4)
   g.rect(-s,-s,2*s,2*s,col,bg,1,1.6);c.restore()
 }
}
export function plotErrors(g,{n,h},anim){
 const {W,H,ctx,label,line,dim,hit,mobile,circle}=g
 const L=mobile?103:119,R=W-33,B=H-176,T=66,Z=H-92
 const x=v=>mix(L,R,v/8),y=d=>mix(T,B,(d-Math.log10(2))/(5-Math.log10(2)))
 const fs=mobile?19:21
 label('Error probability',L,23,fs+3,ink,'left',0,550)
 label('Log scale',R,23,fs,muted,'right')
 for(const [d,str] of [[Math.log10(2),'50%'],[1,'10%'],[2,'1%'],[3,'0.1%'],[4,'0.01%'],[5,'0.001%']]){
   line([[L,y(d)],[R,y(d)]],rule,1.3)
   label(str,L-13,y(d),fs-1,muted,'right',2)
 }
 line([[L,Z],[R,Z]],rule,1.3)
 label('0',L-13,Z,fs+1,violet,'right',2,560)
 for(const offset of [-4,4])line([[L-7,B+45+offset],[L+7,B+36+offset]],muted,1.6)
 for(let j=0;j<=8;j++){
   const u=x(j),dx=(R-L)/8
   line([[u,Z],[u,Z+6]],muted,1)
   label(''+j,u,Z+26,fs+1,n===j?red:muted,'center',2,n===j?600:480)
   hit(u-dx/2,T-5,dx,Z-T+49,'',j)
 }
 label('Channel calls',(L+R)/2,H-21,24,ink,'center',1,530)
 const cursor=x(n)
 line([[cursor,T],[cursor,Z]],ink+'80',1.5,[4,5])
 const at=j=>y((1+(h**j-1)/(h-1))*Math.log10(2))
 let stop=2
 while(at(stop)<=B)stop++
 const cut=Math.log(1+(h-1)*(5/Math.log10(2)-1))/Math.log(h)
 ctx.save();ctx.beginPath()
 ctx.rect(L-15,0,(R-L)*smooth(anim,0,.86)+30,Z+15);ctx.clip()
 line([[L,T],[x(1),at(1)]],ink,3.6)
 const path=Array.from({length:8},(_,i)=>[x(i+1),y((i+2)*Math.log10(2))])
 line(path,blue,3.6)
 for(let i=2;i<=8;i++){
   const [a,b]=path[i-1]
   if(i===n)circle(a,b,15,blue+'26')
   dot(g,0,a,b,i===n?7:5)
 }
 const violetPoint=y(-Math.log10(errors(2,h)[2]))
 // Zero is an isolated row. The dashed line jumps the logarithmic cutoff.
 line([[x(1),at(1)],[x(2),violetPoint],[x(3),Z],[R,Z]],violet,3.2,[7,6])
 for(let i=3;i<=8;i++){
   if(i===n)circle(x(i),Z,15,violet+'26')
   dot(g,2,x(i),Z,i===n?7:5)
 }
 dot(g,2,x(2),violetPoint,h===2?11:6)
 // Mark integer call counts on the interpolated curve.
 const pts=Array.from({length:91},(_,i)=>{
   const u=mix(1,cut,i/90)
   return [x(u),at(u)]
 })
 line(pts,orange,3.8)
 const tip=x(cut)
 g.arrow(tip,B,tip,B+21,orange,3.6,10)
 for(let j=2;j<stop;j++){
   if(j===n)circle(x(j),at(j),14,orange+'25')
   dot(g,1,x(j),at(j),j===n?7:5)
 }
 for(const i of [0,1])circle(x(i),i===0?T:at(1),i===n?9:6,ink,bg,1.8)
 ctx.restore()
 dim(smooth(anim,.56,.92),()=>{
   const offset=tip<x(3)-5?-19:20
   label('Still positive',tip+offset,B+22,fs,red,offset<0?'right':'left',0,555)
   label('Exact zero',x(3)-25,Z-12,fs,violet,'right',0,555)
 })
}

export function plotCalls(g,{h,digits},anim){
 const {W,H,label,line,rect,mobile}=g,fs=mobile?19:21
 const a=mobile?40:55,b=W-a-70
 const values=calls(digits,h)
 const max=Math.max(...values)
 label('Error at most 10'+superscript(-digits),W/2,42,mobile?31:35,ink,'center',1,540)
 for(const [k,val] of values.entries()){
   const y=135+130*k
   const w=(b-a)*val/max*smooth(anim,.05*k,.7+.09*k)
   dot(g,k,a+6,y-24,5)
   label(names[k],a+28,y-24,fs,ink,'left',0,570)
   rect(a,y+4,b-a,31,'#edf1f1','',3)
   rect(a,y+4,w,31,colors[k],'',Math.min(3,w/2))
   label(val.toLocaleString('en-US'),W-a,y+19,mobile?28:32,textColors[k],'right',2,500,80)
 }
 line([[a,H-68],[W-a,H-68]],rule,1)
 label('Calls to reach the target in each example',W/2,H-27,mobile?21:24,ink,'center',1,475)
}

// Disjoint branches assign a single highlighted path to each case.
export function plotRule(g,s,anim){
 const {W,H,label,line,ctx,circle,mobile}=g
 const h=s.infinity?Infinity:s.height
 const winner=classification(h,s.inside),left=mobile?36:65,branch=mobile?135:188
 const ax=mobile?222:308,ay=[94,248,402],end=W-31
 const fs=mobile?20:22
 const conditions=['I ∈ S   or   h = 1','I ∉ S   and   2 ≤ h < ∞','I ∉ S   and   h = ∞']
 label('Channel',left,ay[1]-69,fs,muted,'left',1,540)
 label('pair',left,ay[1]-42,fs,muted,'left',1,540)
 for(let i=0;i<3;i++){
  const active=i===winner,c=active?colors[i]:'#b3c2c5'
  const py=ay[i]
  ctx.beginPath()
  ctx.moveTo(left,ay[1]);ctx.lineTo(branch-47,ay[1]);ctx.bezierCurveTo(branch+28,ay[1],branch-14,py,ax-21,py)
  g.stroke(c,active?4:1.6,active?[]:[4,6])
  circle(ax-20,py,active?7:5,c,bg,1.3)
  if(active)circle(ax-20,py,14,c+'22')
  const xx=ax+9
  label(names[i],xx,py-13,mobile?27:32,active?textColors[i]:muted,'left',1,active?585:460)
  label(conditions[i],xx,py+27,fs-1,active?ink:muted,'left',0)
  if(i<2)line([[xx,py+78],[end,py+78]],rule,1.2)
  // A small qualitative error curve accompanies each branch.
  const x0=mobile?507:W-230,w=end-x0
  line([[x0,py+41],[end,py+41]],rule,1.3)
  const trace=[]
  for(let j=0;j<=90;j++){
    const t=j/90
    const base=winner===1?h:2
    const d=[Math.exp(-1.68*t),.055+.945*Math.exp(-.35*(base**(3.6*t)-1)/(base-1)),Math.max(0,1-t/.49)][i]
    trace.push([x0+t*w,py+41-83*d])
  }
  const l=active?Math.max(2,Math.ceil(smooth(anim,.04,.88)*trace.length)):trace.length
  line(trace.slice(0,l),c,active?3.4:2)
  if(active)circle(...trace[l-1],5,c,bg,1.4)
 }
 // The incoming branch is common to all three cases.
 line([[left,ay[1]],[branch-47,ay[1]]],colors[winner],4)
 circle(left,ay[1],10,ink,bg,1.7)
 label('Optimal adaptive discrimination',W/2,505,23,muted,'center',1,475)
}
