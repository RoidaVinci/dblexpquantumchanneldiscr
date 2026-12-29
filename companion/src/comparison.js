import {ink,blue,red,orange,muted,violet,rule,bg,percent,sci,lower,tau,mix,smooth,compact} from './ink.js'
import {bench,TRIALS,floor,error,readReset,counts,optimal,clamp} from './model.js'
import data from './frontier.csv'
export const points=data.trim().split(/\r?\n/).slice(1).map(l=>l.split(',').map(Number))
export const near=x=>points.reduce((a,b)=>Math.abs(a[0]-x)<Math.abs(b[0]-x)?a:b)
export function scaleChart(g,s){
 const {W,mobile,label,circle,ctx,line,rect,hit,dim}=g,{n,scale}=s
 const a=mobile?71:84,R=W-31,top=68,B=403
 const max=Math.max(6,n),unit=(R-a)/(max-1)
 const toX=i=>a+unit*(i-1)
 const q=i=>-Math.log10(error(i)), maxq=q(max)
 const t=(v)=>scale===0?v:scale===1?-Math.log10(v):Math.log2(-Math.log2(v))
 const range=scale===0?.2:scale===1?Math.ceil(maxq/4)*4:Math.ceil(t(error(max)))
 const toY=v=>B-(B-top)*v/range
 const title=['Error probability','Error exponent   −log₁₀ P','Double logarithm   log₂(−log₂ P)'][scale]
 label(title,a,26,mobile?19:20,ink,'left',0,540)
 label(n+' call'+(n===1?'':'s'),R,26,18,muted,'right',2)
 for(let i=0;i<=4;i++){
  const v=i*range/4,y=toY(v)
  line([[a,y],[R,y]],rule,1.15)
  label(scale===0?Math.round(100*v)+'%':+v.toFixed(2)+'',a-11,y,17,muted,'right',2)
 }
 const fs=mobile?16:18
 for(let i=1;i<=max;i++){
   const x=toX(i)
   line([[x,B],[x,B+6]],muted)
   label(''+i,x,B+27,fs,i===n?red:muted,'center',2)
   const desc=i+' call'+(i===1?'':'s')+'\nOne qubit   '+sci(error(i))+'\nLower bound   '+sci(floor(i))+'\nRead and reset   '+sci(readReset(i))
   hit(x-unit*.45,top-14,unit*.9,B-top+54,desc,{n:i})
 }
 line([[toX(n),top-9],[toX(n),B]],ink+'88',1.3,[3,5])
 const series=[[floor,blue,true],[error,orange,false]]
 if(s.read)series.unshift([readReset,violet,false])
 const show=s.running?Math.max(1,smooth(s.progress,0,.72)*max):max
 for(const [fn,c,dash] of series) {
   const pts=Array.from({length:max},(_,i)=>[toX(i+1),toY(t(fn(i+1)))])
   ctx.save();ctx.beginPath();ctx.rect(0,0,toX(show)+8,B+10);ctx.clip()
   line(pts,c,3.3,dash?[9,7]:[])
   pts.forEach(([x,y],i)=>{
    if(i+1===n) circle(x,y,13,c+'2a')
    if(dash)rect(x-5,y-5,10,10,c,bg,1,1.3)
    else circle(x,y,i+1===n?7:5.1,c,bg,1.6)
   })
   ctx.restore()
 }
 const others=mobile?'Common bound':'Parallel and classical floor'
 line([[a-15,459],[R,459]],rule)
 label('One qubit',a-15,493,fs,ink,'left')
 label(sci(error(n)),W*.486,493,mobile?20:24,red,'right',2)
 label(others,W*.521,493,fs,ink,'left')
 label(sci(floor(n)),R,493,mobile?20:24,blue,'right',2)
}
export function compare(g,s){
 const {W,H,mobile,label,circle,ctx,line,rect,hit}=g
 const n=s.n,L=mobile?220:237,R=W-(mobile?165:180),count=n,dx=(R-L)/Math.max(1,count-1)
 const labels=['Entangled parallel','Classical feedback','One qubit'],clr=[ink,blue,orange]
 const targets=s.goal!==undefined
 const q=targets?counts(s.goal):null
 label(targets?'Calls for error ≤ 10'+(''+(-s.goal)).split('').map(c=>c==='-'?'⁻':'⁰¹²³⁴⁵⁶⁷⁸⁹'[+c]).join(''):'Same detector, '+n+' call'+(n===1?'':'s'),W/2,42,mobile?27:33,ink,'center',1,530)
 for(let i=0;i<3;i++){
   let y=130+i*133,c=clr[i],n0=targets?i===2?q.q:q.limited:n
   label(labels[i],19,y-5,mobile?18:21,c,'left',0,570)
   label(['Joint input','Records only','Coherent'][i],19,y+22,mobile?16:17,muted,'left')
   if(targets){
    let length=(R-L)*n0/Math.max(q.limited,q.q)
    if(s.running)length*=.05+.95*smooth(s.progress,0,.53)
    rect(L,y-14,R-L,31,'#f0f3f2','',3)
    rect(L,y-14,Math.max(6,length),31,c,'',3)
    label((i===2?'':'≥ ')+n0,W-23,y-2,mobile?25:30,c,'right',2)
    label(i===2?'suffice':'needed',W-23,y+27,16,muted,'right')
   }else{
    let r=Math.min(17,dx*(s.intervention?.22:.31))
    if(i===0){
      line([[L,y-38],[R,y-38]],c,1.9)
      line([[L,y+38],[R,y+38]],c,1.9)
    }
    for(let j=0;j<n;j++){
      let x=n===1?(L+R)/2:L+j*(R-L)/(n-1)
      let next=L+(j+1)*(R-L)/(n-1)
      const fill=j===s.index||s.running&&j===Math.floor((s.time*.86)%n)||i===0
      if(i===0)line([[x,y-38],[x,y+38]],c,1.4)
      if(i&&j<n-1){
       line([[x,y],[next,y]],c,2.8,i===1?[4,5]:[])
       if(i===2&&s.intervention===j+1){
        const cut=(x+next)/2
        line([[cut,y-15],[cut,y+15]],bg,9)
        line([[cut-4,y+7],[cut+4,y-7]],ink,2.8)
        label('Measured',cut,y+43,17,ink)
       }
      }
      rect(x-r,y-r*1.25,r*2,r*2.5,fill?c:bg,c,3,1.6)
      circle(x,y-r*.48,2.9,fill?bg:c)
      circle(x,y+r*.48,2.9,fill?bg:c)
    }
    label(i===2?'=':'≥',R+33,y-20,20,c,'left')
    label(i===2?sci(error(n),1):lower(floor(n),1),W-16,y+15,mobile?16:19,c,'right',2)
   }
   if(i<2)line([[17,y+69],[W-17,y+69]],rule)
 }
 label(targets?'Ideal probabilities, integer call counts':'Error probability with equal prior odds',W/2,493,mobile?19:21,muted,'center',1)
}
export function signPlot(g,s){
 const {W,mobile,ctx,label,line,circle,rect,dim}=g
 const m=s.hiddenSign?1:0,t=s.running&&s.cue==='erase'?smooth(s.progress,.18,.58):m
 const p=optimal.e
 const sz=mobile?117:152,h=92
 const center=[W*.255+7,W*.745+7]
 label('Memory measurement along X',W/2,30,mobile?20:22,ink,'center',0,550)
 for(const i of [0,1]){
  const k=center[i],c=i?violet:blue
  label(i?'X printed first':'Z printed first',k,88,mobile?24:30,c,'center',1,540)
  for(const j of [0,1])label(j?'−':'+',k+(j-.5)*sz,134,28,ink,'center',2)
  for(let row=0;row<2;row++){
    const y=159+row*(h+6)
    dim(1-t,()=>{
     label(row?'j −':'j +',k-sz-10,y+h/2,mobile?16:20,muted,'right',2)
     for(let col=0;col<2;col++){
      const yes=(col^row^i)===0
      const x=k+(col-1)*sz
      rect(x+2,y,sz-4,h,yes?c:(i?'#eeeaf5':'#e1efef'),'',2)
      label(percent((yes?1-p:p)/2),x+sz/2,y+h/2,mobile?21:25,yes?'white':ink,'center',2)
     }
    })
  }
  dim(t,()=>{
   for(let col=0;col<2;col++){
    const x=k+(col-1)*sz
    rect(x+2,159+47*t,sz-4,h,'#e0e8e8','',3)
    label('50%',x+sz/2,159+47*t+h/2,27,ink,'center',2)
   }
   label('Sign withheld',k,338,19,muted)
  })
 }
 line([[W/2,62],[W/2,370]],rule)
 line([[36,390],[W-36,390]],rule)
 label('Best final accuracy',W/2,429,21,muted)
 label(t>=.5?'50%':'97.3997%',W/2,484,45,t>=.5?ink:blue,'center',1,600)
}
export function frontier(g,s){
 const {W,mobile,label,rect,line,circle,hit}=g
 const a=84,R=W-44,B=411,T=74
 const x=d=>a+(R-a)*(d-50)/(86-50), y=e=>B-(B-T)*(e-2.5)/2
 const point=near(s.backup)
 label('Minimum intact error',a,27,21,ink,'left',0,560)
 for(let i=2.5;i<=4.51;i+=.5){
  line([[a,y(i)],[R,y(i)]],rule,1.2)
  label(i.toFixed(1)+'%',a-12,y(i),17,muted,'right',2)
 }
 for(let j=50;j<=85;j+=5)label(j+'%',x(j),B+29,16,muted,'center',2)
 line(points.map(([d,e])=>[x(d),y(e)]),blue,3.6)
 let [u,v]=point
 line([[x(u),B],[x(u),y(v)],[a,y(v)]],orange,1.75,[5,6])
 circle(x(u),y(v),15,orange+'32')
 circle(x(u),y(v),7,orange,bg,2.25)
 const right=u>71
 label(v.toFixed(5)+'%',x(u)+(right?-15:15),y(v)-24,21,red,right?'right':'left',2)
 label('Required accuracy outside the next probe',W/2,489,mobile?20:24,muted,'center',1)
 hit(a-6,T-16,R-a+12,B-T+30,'',{curve:true,a,R})
}

// Use a common unit in the two arrays. Start at the 50% error of a fair guess.
export function halves(g,s){
 const {W,label,rect,line,mobile,hit,ctx}=g
 const step=s.running&&!s.hold?1+Math.floor(Math.min(.999,s.progress/.75)*s.n):s.n
 const max=Math.max(-Math.log2(2*error(s.n)),-Math.log2(2*floor(s.n)))
 const cols=max<=64?10:max<=128?14:max<=256?18:max<=512?24:32
 const margin=mobile?15:26,width=W/2-margin*2
 const cell=Math.min(width/cols,276/Math.ceil(max/cols),42)
 const pad=(width-cols*cell)/2
 label(step+(step===1?' call':' calls'),W/2,27,30,ink,'center',1,560)
 line([[W/2,65],[W/2,443]],rule,1.2)
 for(const side of [0,1]){
   const left=W*side/2+margin,middle=W*(side+.5)/2
   const amount=-Math.log2(2*(side?error(step):floor(step)))
   const col=side?orange:blue
   const word=side?'One qubit':'Parallel or classical'
   label(word,middle,85,mobile?22:25,ink,'center',0,570)
   const num=String(+amount.toFixed(2))
   label((side?'≈ ':'≤ ')+(side?num:(Math.ceil(100*amount)/100).toFixed(2)),middle,128,mobile?31:37,side?red:blue,'center',2)
   const rows=Math.ceil(max/cols),gap=Math.max(1.6,cell*.19)
   const y0=168,x0=left+pad
   ctx.beginPath()
   for(let j=0;j<rows*cols;j++){
     const x=x0+cell*(j%cols),y=y0+cell*Math.floor(j/cols)
     ctx.roundRect(x+gap/2,y+gap/2,cell-gap,cell-gap,Math.min(2,cell*.11))
   }
   ctx.fillStyle='#e8edec';ctx.fill()
   const n=Math.floor(amount)
   ctx.beginPath()
   for(let j=0;j<Math.ceil(amount);j++){
     const x=x0+cell*(j%cols),y=y0+cell*Math.floor(j/cols)
     const w=j===n?amount-n:1
     if(w>.001)ctx.roundRect(x+gap/2,y+gap/2,(cell-gap)*w,cell-gap,Math.min(2,cell*.11))
   }
   ctx.fillStyle=col;ctx.fill()
   hit(left,75,width,370,word+'\n'+(side?'Error = ':'Error ≥ ')+sci(side?error(step):floor(step),3))
 }
 line([[25,463],[W-25,463]],rule,1.2)
 label('Error halvings from a fair guess',W/2,499,23,muted,'center',1)
}

export function benchPlot(g,s){
 const {W,mobile,label,rect,line,circle,hit,ctx}=g
 const L=53,R=W-35,T=90,B=400,lo=650,hi=1150
 const x=k=>L+(k-lo)*(R-L)/(hi-lo),y=p=>B-(B-T)*p/.016
 const cut=s.cut
 label('14,000 independent trials',W/2,28,mobile?26:31,ink,'center',1,540)
 for(let tick=0;tick<=3;tick++){
  let u=tick*.005
  line([[L,y(u)],[R,y(u)]],rule,1)
  label(+(u*100).toFixed(1)+'%',L-8,y(u),16,muted,'right',2)
 }
 for(let i=700;i<=1100;i+=100){
  label(i.toLocaleString('en-US'),x(i),425,17,muted,'center',2)
 }
 for(let i=0;i<2;i++){
  const {density}=bench[i],col=i?orange:blue,u=[]
  for(let k=lo;k<=hi;k++)u.push([x(k),y(density[k])])
  ctx.save();ctx.beginPath()
  ctx.moveTo(L,B)
  for(const v of u)ctx.lineTo(v[0],v[1])
  ctx.lineTo(R,B);ctx.closePath();ctx.clip()
  rect(L,T,R-L,B-T,col+'14')
  rect(L,T,x(cut)-L,B-T,col+'53')
  ctx.restore()
  line(u,col,3)
 }
 line([[x(cut),80],[x(cut),B]],ink,1.8,[6,5])
 circle(x(cut),B,6,ink,bg,1.5)
 label('Pass ≤ '+cut,clamp(L+70,x(cut),R-70),65,mobile?18:20,ink,'center',2)
 label('Number of errors',W/2,478,23,ink,'center',1)
 hit(L,65,R-L,B-55,'',{cut:true,L,R})
}
