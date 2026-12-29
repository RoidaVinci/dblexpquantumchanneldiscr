import {CubicBezierCurve,Vector2,Vector3} from 'three'
import img from '../graphics/instrument.png'
import anchor from '../graphics/anchors.json'
import {memoryPose} from './states.js'
import {blue,orange,red,ink,rule,muted,PI,tau,mix,smooth,bg} from './ink.js'
export const device=new Image()
device.src=img
function spin(g,x,y,r,memory=undefined) {
 const isMemory=memory!==undefined,col=isMemory?orange:blue
 const {ctx,circle,arrow}=g
 ctx.save()
 ctx.translate(x,y)
 let shade=ctx.createRadialGradient(-r*.39,-r*.44,r*.04,-r*.13,-r*.21,1.24*r)
 const color=isMemory?['#fff9dd','#ffba75','#f7662a','#af301b']:['#effffe','#70dbd8','#0a9caa','#135270']
 color.forEach((c,i)=>shade.addColorStop([0,.38,.74,1][i],c))
 const k=isMemory?1.28:1
 circle(0,0,r*k,bg,col,1.4)
 circle(0,0,r*k,shade)
 ctx.fillStyle='#fff3';ctx.beginPath();ctx.ellipse(-.28*r,-.44*r,.39*r,.2*r,-.45,0,tau);ctx.fill()
 if(!isMemory){
  // Both one-spin marginals of the encoded probe are I/2.
  ctx.beginPath();ctx.ellipse(0,0,r*1.32,r*.33,0,0,tau);g.stroke(col+'90',1.45,[3,4])
  ctx.beginPath();ctx.ellipse(0,0,r*1.32,r*.33,0,0,PI);g.stroke('#dcfffc',1.65)
  circle(0,0,5.4,ink,'white',2.5)
 }else if(memory){
  const radius=r*k
  // Use the same perspective on the equator and the two conditional states.
  const equator=Array.from({length:61},(_,i)=>{
   const t=tau*i/60
   const [u,w]=memory.project(new Vector3(Math.cos(t),0,Math.sin(t)))
   return [u*radius,w*radius]
  })
  g.line(equator,'#fff5e5b0',1.6)
  for(const {point:[u,w],color} of memory.tips){
    const dx=u*radius,dy=w*radius,d=Math.hypot(dx,dy)
    if(d<2)continue
    if(d<11){circle(dx,dy,3.5,color,'white',2);continue}
    arrow(0,0,dx,dy,'#fffefa',7.3,Math.min(17,d*.64))
    arrow(0,0,dx,dy,color,4.1,Math.min(14,d*.55))
  }
  circle(0,0,4.4,ink,'white',2)
 }
 ctx.restore()
}
function strand(g,curve,progress,c,dashed=false,why=true){
 let pts=curve.getPoints(100).map(p=>[p.x,p.y])
 g.line(pts,bg,7)
 g.line(pts,c,dashed?2.35:3,dashed?[6,6]:[])
 if(why){
  const a=curve.getPoint(.49),b=curve.getPoint(.52)
  g.arrow(a.x,a.y,b.x,b.y,c,2.3,12)
 }
 if(progress>=0&&progress<=1){
  const p=curve.getPoint(progress)
  g.circle(p.x,p.y,9,c+'25');g.circle(p.x,p.y,5,c,bg,1.6)
 }
}
const curve=(...p)=>new CubicBezierCurve(...p.map(v=>new Vector2(...v)))
export function apparatus(g,s){
 const {ctx,W,mobile,hit,label,line,circle,rect,leader}=g
 const dense=!!s.inset
 const k=dense?1:mobile?.682:1.02, top=dense?0:mobile?82:-5
 ctx.save()
 ctx.translate((W-1000*k)/2,top);ctx.scale(k,k)
 const fs=s.largeType??(mobile?25:18)
 const {letter='B',sign='+',time=0}=s
 const phase=s.phase??(s.drawing?.068+.91*s.progress:(time*.27+.068)%1)
 const signs=[sign,letter==='A'?sign:sign==='+'?'−':'+']
 const cue=s.cue
 // Soft ruled plane, centered under the apparatus
 ctx.save()
 ctx.translate(481,335);ctx.transform(1,.176,-.35,.5,0,0)
 const fade=ctx.createRadialGradient(0,0,75,0,0,475)
 fade.addColorStop(0,'#b6cace8a');fade.addColorStop(1,'#bfd1cf00')
 ctx.strokeStyle=fade;ctx.lineWidth=1.2;ctx.beginPath()
 for(let j=-15;j<=15;j++){
  ctx.moveTo(j*34,-460);ctx.lineTo(j*34,460)
  ctx.moveTo(-470,j*34);ctx.lineTo(470,j*34)
 }
 ctx.stroke();ctx.restore()
 if(device.complete && device.naturalWidth)ctx.drawImage(device,0,0,1000,564)
 const [mx,my]=anchor.memory
 const rt=curve([882,326],[885,482],[568,476],[mx+50,my+53])
 const ret=curve([mx-56,my+39],[64,361],[52,296],[66,224])
 const feed=s.noMemory?'#86969a':orange
 strand(g,rt,(phase-.53)/.34,feed,s.noMemory)
 strand(g,ret,(phase-.87)/.13,feed,s.noMemory)
 line([[66,224],[66,161],[122,81]],feed,2,[5,5])
 if(cue==='reset')label('Classical record',536,477,fs,muted)
 for(const [j,i] of [-1,1].entries()){
  const [ax,ay]=anchor['start'+i], [bx,by]=anchor['enter'+i]
  const [x0,y0]=anchor['spin'+i], [tx,ty]=anchor['exit'+i]
  const t=smooth(phase,.045,.236),disp=(s.running||time>0)?t:0
  const x=mix(x0,bx-6,disp),y=mix(y0,by-1,disp)
  line([[ax,ay],[bx,by]],blue,2.8)
  circle(ax,ay,4,blue)
  g.arrow(ax,ay,ax+25,ay+4.4,blue,2.5,11)
  g.dim(1-smooth(t,.77,1),()=>spin(g,x,y,27))
  if(t>.97)g.dim(smooth(phase,.82,1),()=>spin(g,x0,y0,27))
  const toY=j?279:202
  const endX=825
  strand(g,curve([tx,ty],[tx+47,ty+8],[775,toY],[endX,toY]),(phase-.31)/.19,blue,false,false)
 }
 const size=mobile?1.07:1
 ctx.save();ctx.translate(883,243);ctx.scale(size,size)
 ctx.shadowColor='#1a455526';ctx.shadowBlur=16;ctx.shadowOffsetY=7
 rect(-57,-90,114,176,'#142d38','',15)
 ctx.shadowBlur=0;ctx.shadowOffsetY=0
 rect(-54,-87,108,170,'','#445968',13,1.5)
 for(let j=0;j<2;j++){
  const cy=j===0?-41:37
  rect(-44,cy-34,88,68,'#e6f4f0','#334a4e',7,2)
  const show=!s.unread&&(s.keepSigns||s.drawing||phase<.21||phase>.445)
  label(show?signs[j]:'·',1,cy-1,54,ink,'center',2,500)
 }
 ctx.restore()
 if(!s.noMemory){
  const memory=s.memory??(s.state?memoryPose({...s,blend:s.drawing?smooth(phase,.52,.87):1}):null)
  spin(g,mx,my,36,memory)
 }
 else {
  rect(mx-47,my-33,94,60,'#f0f4f3',muted,7,1.8)
  label('0 1',mx,my,27,muted,'center',2)
 }
 if(!s.minimal){
 label('Spin pair',94,28,fs+2,ink,'left',0,535)
 label('X and Z measurements',548,25,fs+1,ink,'center',0,535)
 label('Readings',883,110,fs+2,ink,'center',0,535)
 line([[883,131],[883,151]],muted,1.1)
 leader([[mx,my+109],[mx,491],[269,491]],s.noMemory?'Read and reset':'One memory qubit','left',s.noMemory?muted:red,fs+2)
 if(cue!=='reset'){
  label(s.lab?'Call '+(s.index+1)+' / '+s.n:'Feedback',780,468,fs+1,red,'center',0,525)
 }
 }
 if(!s.minimal&&(cue==='agree'||cue==='different'||cue==='sign'||s.lab)){
  label(letter+(letter==='A'?'  ·  Equal':'  ·  Opposite'),865,365,fs+1,ink,'center',1,560)
 }
 ctx.restore()
 if(dense)return
 function region(x,y,w,h,desc,act){hit(x*k+(W-1000*k)/2,top+y*k,w*k,h*k,desc,act)}
 region(102,50,169,183,'Each spin alone is unpolarized. The pair is prepared jointly with the qubit.','detector')
 region(327,57,339,205,'One X measurement and one Z measurement. Either spin can receive either axis.','detector')
 region(157,272,143,148,'The qubit carries the relative phase to the next preparation.','states')
 region(804,135,148,199,'The order of the two signs is hidden.','tree')
}
export function drawMark(canvas){
 const c=canvas.getContext('2d')
 c.clearRect(0,0,156,126)
 c.lineWidth=5.2
 for(let i=0;i<2;i++){
  c.strokeStyle=i===0?blue:orange
  c.beginPath();c.ellipse(78,63,67,28,i===0?-.57:.57,0,2*PI);c.stroke()
 }
 c.beginPath();c.arc(78,63,11,0,tau);c.fillStyle=ink;c.fill()
 c.beginPath();c.moveTo(49,117);c.lineTo(105,10);c.strokeStyle=ink;c.lineWidth=4.1;c.stroke()
 c.beginPath();c.moveTo(104,4);c.lineTo(88,19);c.lineTo(105,28);c.fill()
}
