import {blue,ink,orange,red,muted,rule,bg,mix,smooth,sci,superscript} from './ink.js'
import {clamp,error,denom,MAX_N} from './model.js'

// The ratio (1/2)/P exceeds Number.MAX_VALUE at ten calls.
export const factors=Array.from({length:MAX_N+1},(_,n)=>({
  qubit:denom(n),limit:n?2n*9n**BigInt(n):1n
}))
const pow=e=>10n**BigInt(e)
const ranges=[5000n,5000n,5000n,5000n,80000n,5n*pow(9),2n*pow(19),
  4n*pow(38),14n*pow(76),16n*pow(153),2n*pow(308)]
const unit=1000000000000n
// Convert to floating point after scaling by the axis maximum.
export const position=(value,ceiling)=>Number(value*unit/ceiling)/1e12
function abbreviated(v,digits=4){
 if(v<100000n)return v.toLocaleString('en-US')
 const exp=String(v).length-1
 const div=pow(exp+1-digits)
 const q=Number((v+div/2n)/div)/10**(digits-1)
 return q.toFixed(digits-1).replace(/\.?0+$/,'')+' × 10'+superscript(exp)
}
export function factorLabel(n){
 const q=factors[n].qubit
 return q<100000n?q.toLocaleString('en-US'):'≈ '+abbreviated(q)
}
export function climbPose(progress,n=10){
 const q=clamp(0,(progress-.015)/.846,1)
 const t=n*(q*.83+.17*q*q)
 const step=Math.min(n,Math.floor(t+1e-9))
 const next=Math.min(n,step+1)
 const phase=t-step
 const a=ranges[step],b=ranges[next]
 const zoom=a===b?0:smooth(phase,.38,.97)
 // Integer ratios avoid overflow at the last frame.
 const m=1000000n,u=BigInt(Math.round(zoom*Number(m)))
 const ceiling=a===b?a:a+(b-a)*(u**4n)/(m**4n)
 return {t,step,next,phase,active:phase<.39?step:next,ceiling}
}
function tick(v){
 if(v<10000n)return v.toLocaleString('en-US')
 const s=String(v),mantissa=Number(s.slice(0,3))/100
 return mantissa+'×10'+superscript(s.length-1)
}
export function climb(g,p){
 const {W,H,ctx,mobile,label,line,circle,rect,dim,hit}=g
 const {step,next,phase,ceiling,active:stage}=climbPose(p.running?p.progress:1,p.n)
 const L=mobile?115:131,R=W-(mobile?34:42),T=113,B=H-101,dx=(R-L)/10
 const x=n=>L+dx*n,y=v=>B-(B-T)*Math.min(2,position(v,ceiling))
 const v=factors[stage]
 const m=mobile?18:20
 label('Error reduction factor',L,29,mobile?22:23,ink,'left',0,550)
 label(stage+(stage===1?' call':' calls'),R,29,21,muted,'right',2)
 // Tick coordinates are raw ratios. The moving scale is always linear.
 for(let j=1;j<=4;j++){
   const ref=ceiling*BigInt(j)/4n,yy=y(ref)
   line([[L,yy],[R,yy]],j===4?'#a6b6b9':rule,j===4?1.6:1,j===4?[5,6]:[])
   label(tick(ref),L-12,yy,m,muted,'right',2,480,L-17)
 }
 line([[L,B],[R,B]],'#95a8ad',1.4)
 label('0',L-12,B,m,muted,'right',2)
 for(let j=0;j<=10;j++){
   const px=x(j)
   line([[px,B],[px,B+6]],j===stage?ink:'#98acb0',1.3)
   label(String(j),px,B+27,m,j===stage?red:muted,'center',2)
   if(!j)continue
   const h=factors[j]
   hit(px-dx*.47,59,dx*.94,B-14,j+(j===1?' call':' calls')+
      '\nOne qubit   '+factorLabel(j)+
      '\nParallel or classical   ≤ '+h.limit.toLocaleString('en-US')+
      '\nQubit error   '+sci(error(j),2),{n:j})
 }
 label('Detector calls',(L+R)/2,B+68,23,ink,'center',1,525)
 const headroom=54
 const top=T-headroom
 const paths={}
 const reach=step===next?1:smooth(phase,.025,.58)
 for(const key of ['limit','qubit']){
   const arr=[[x(0),y(factors[0][key])]]
   const last=step===next?step:next
   for(let i=1;i<=last;i++){
     const part=i===next&&step!==next?reach:1
     const y0=y(factors[i-1][key]),y1=y(factors[i][key])
     for(let j=1;j<=28;j++){
       const r=part*j/28
       const amount=r**(key==='qubit'?4:2.2)
       arr.push([x(i-1+r),mix(y0,y1,amount)])
     }
   }
   paths[key]=arr
 }
 const a=paths.qubit,c=paths.limit,head=a.at(-1)
 ctx.save()
 ctx.beginPath();ctx.rect(L-15,top,R-L+30,B-top+17);ctx.clip()
 const fill=ctx.createLinearGradient(0,T,0,B)
 fill.addColorStop(0,'#f1663938');fill.addColorStop(1,'#f1663904')
 ctx.beginPath();ctx.moveTo(L,B)
 for(const p of a)ctx.lineTo(...p)
 ctx.lineTo(head[0],B);ctx.closePath();ctx.fillStyle=fill;ctx.fill()
 line(c,blue,3.6,[8,7])
 line(a,orange,4.8)
 for(let j=0;j<=stage;j++){
   const px=x(j)
   if(j===next&&step!==next&&reach<1)continue
   const cy=y(factors[j].limit),qy=y(factors[j].qubit)
   if(j===0){circle(px,cy,5,ink,bg,1.3);continue}
   rect(px-5,cy-5,10,10,blue,bg,1,1.4)
   if(Math.abs(cy-qy)>7||j===stage)circle(px,qy,5.3,orange,bg,1.65)
 }
 if(step||phase>0){
   const [cx,cy]=c.at(-1)
   rect(cx-6,cy-6,12,12,blue,bg,1.3,1.8)
   circle(...head,15,orange+'24')
   circle(...head,8,orange,bg,2)
 }
 ctx.restore()
 if(head[1]<top){
   const pass=a.findIndex(point=>point[1]<top)
   const px=pass>0?a[pass][0]:head[0]
   g.arrow(px,top+18,px,top-10,orange,3.8,16)
 }
 const tx=stage<=4?R-(mobile?211:305):L+24
 const size=mobile?28:36,tw=mobile?216:307
 const middle=T+41
 rect(tx-11,middle-19,tw+18,181,bg)
 label('One qubit',tx,middle,m,red,'left',0,550)
 label(factorLabel(stage),tx,middle+39,size,red,'left',2,500,tw)
 label('Parallel or classical',tx,middle+101,m,blue,'left',0,550)
 label((stage?'≤ ':'')+v.limit.toLocaleString('en-US'),tx,middle+139,mobile?25:31,blue,'left',2,500,tw)
}
