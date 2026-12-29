import {Vector3,Quaternion,Euler} from 'three'
import {ink,violet,muted,blue,red,orange,bg,pale,ash,rule,percent,tau,PI,mix,smooth} from './ink.js'
import {bias,overlap} from './model.js'
const vec=(a,b)=>new Vector3(Math.sin(a)*Math.cos(b),Math.cos(a),Math.sin(a)*Math.sin(b))
// The apparatus and its magnified memory use the same camera and state.
export function memoryPose(s){
 const q=new Quaternion().setFromEuler(new Euler(s.pitch??.345,s.yaw??-.49,.015,'XYZ'))
 const project=v=>{
   const p=v.clone().applyQuaternion(q)
   return [p.x,-p.y,p.z]
 }
 const angle=state=>2*Math.atan2(state.v,state.u)
 const a=angle(s.state),b=angle(s.pre??s.state)
 const t=s.blend??(s.running?smooth(s.progress,.024,.36):1),v=s.visibility??1
 const rad=mix(b,a,t),x=Math.sin(rad)*v,z=Math.cos(rad)
 const tips=(Math.abs(x)<1e-12?[1]:[-1,1]).map(sign=>{
  const point=project(new Vector3(sign*x,z,0))
  const color=Math.abs(x)<1e-6?ink:sign===1?blue:violet
  return {sign,point,color}
 })
 return {a,b,t,v,rad,tips,project}
}
export function sphereCore(g,s,x,y,r){
 const {ctx,label,line,circle,arrow,mobile}=g
 const {a,b,t,v,rad,tips,project}=s.memory??memoryPose(s)
 const toScreen=([u,w,depth])=>[x+u*r,y+w*r,depth]
 const f=v=>toScreen(project(v))
 function arc(fun,col,w,dashed=false,clip=0){
   let pts=[]
   for(let j=0;j<=120;j++){
    const p=f(fun(j/120))
    if(p[2]*clip>=-1e-5)pts.push(p)
    else if(pts.length){line(pts,col,w,dashed?[3,6]:[]);pts=[]}
   }
   if(pts.length)line(pts,col,w,dashed?[3,6]:[])
 }
 const sh=ctx.createRadialGradient(x-76,y-85,10,x-45,y-46,r*1.28)
 sh.addColorStop(0,'#ffffff');sh.addColorStop(.63,'#eff8f77a');sh.addColorStop(.94,'#dce9eab0');sh.addColorStop(1,'#dae6e5')
 circle(x,y,r,sh,'#a4b7ba',1.25)
 for (let side of [-1,1]){
 for(let i=1;i<12;i++)
  arc(t=>vec(i*PI/12,t*tau),i===6?(side>0?'#637f87':'#c1d0d2'):(side>0?'#b9d3d6':'#e4ebed'),i===6?1.45:1,i===6&&side===-1,side)
 for(let i=0;i<12;i++)arc(t=>vec(t*tau,i*PI/12),i===0?(side>0?'#6f898d':'#b7c9cc'):(side>0?'#b7d0d3':'#e3ebec'),i===0?1.45:1,false,side)
 }
 for(let [v,name] of [[new Vector3(1,0,0),'X'],[new Vector3(0,1,0),'Z'],[new Vector3(0,0,-1),'Y']]){
   const a=f(v.clone().multiplyScalar(-1.07)),b=f(v.clone().multiplyScalar(1.1)),l=f(v.clone().multiplyScalar(1.202))
   line([a,[x,y]],'#85999b',1.25,[5,5]);arrow(x,y,b[0],b[1],muted,1.35,8)
   label(name,l[0],l[1],21,ink,'center',3)
 }
 // Interpolate between the conditional states for display.
 if(a!==b&&v>.99&&t<1) for(let i of [-1,1])arc(u=>vec(i*mix(b,a,u),0),i===1?blue+'7a':violet+'7a',3.6,true)
 for(const {sign:i,point,color:col} of tips){
   const p=toScreen(point)
   const len=Math.hypot(p[0]-x,p[1]-y)
   if(len>9){
    arrow(x,y,p[0],p[1],'white',9,Math.min(21,len*.67))
    arrow(x,y,p[0],p[1],col,5.5,Math.min(18,len*.6))
   }
   circle(p[0],p[1],15,col+'2d')
   circle(p[0],p[1],6.9,col,'white',2)
   if(!s.compact&&tips.length===2&&rad>.22&&rad<PI-.21&&Math.abs(p[0]-x)>20){
    const ex=p[0]+Math.sign(p[0]-x)*20,ey=p[1]+(Math.abs(p[0]-x)<85?18:-23)
    label(i===1?'Z first':'X first',ex,ey,mobile?18:19,col,'center',0,545)
   }
 }
 circle(x,y,5,ink,'white',2)
 return rad
}
export function sphere(g,s){
 const {W,H,ctx,label,line,circle,arrow,rect,dim,mobile}=g
 const x=mobile?258:351,y=271,r=mobile?179:206
 const rad=sphereCore(g,s,x,y,r)
 const L=mobile?505:676, R=W-23
 line([[L-22,77],[L-22,450]],rule,1.25)
 const d=Math.abs(Math.sin(rad))*(s.visibility??1),ov=Math.sqrt(Math.max(0,1-d*d))
 label('Call '+(s.index+1)+' / '+s.n,L,95,mobile?17:20,muted,'left',2)
 label(s.letter==='B'?'Opposite':'Equal',L,137,mobile?24:32,ink,'left',1,520)
 label(s.visibility===0?'Root fidelity':'Overlap',L,210,mobile?18:20,muted,'left')
 label(ov<1e-10?'0':ov>.99995&&d>0?'≈ 1':ov.toFixed(4),L,246,mobile?30:37,ink,'left',2)
 rect(L,276,R-L,5,rule,'',2)
 rect(L,276,(R-L)*ov,5,blue,'',2)
 label(mobile?'Accuracy':'Best qubit guess',L,346,mobile?18:20,muted,'left')
 label(d<.0001&&d>0?'≈ 50%':percent((1+d)/2,2),L,390,mobile?28:37,red,'left',2,500,R-L)
 rect(L,419,R-L,5,rule,'',2);rect(L,419,(R-L)*(1+d)/2,5,orange,'',2)
}
