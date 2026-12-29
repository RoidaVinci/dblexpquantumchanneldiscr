import {blue,ink,muted,red,orange,rule,ash,percent,sci,tau,smooth,mix,bg} from './ink.js'
import {R,Z,denom,setting,outcomes,initial,branch,bias,clamp} from './model.js'
function wire(g,p,q,c,w){
 const {ctx}=g,h=(p[0]+q[0])/2
 ctx.beginPath();ctx.moveTo(...p);ctx.bezierCurveTo(h,p[1],h,q[1],q[0],q[1]);g.stroke(c,w)
}
export function tree(g,s){
 const {W,H,label,circle,hit,line,rect,mobile}=g,n=s.n
 const x=k=>66+(W-143)*k/n, y=(k,j)=>57+320*(j+.5)/2**k
 const focus=s.index+1
 const path=branch(n,s.letters)
 const choices=path.map(x=>x.letter).join('')
 let nodes=[{state:initial,p:1,log:0,l:'',loc:[x(0),y(0,0)]}]
 for(let k=0;k<=n;k++){
   label(k?'0'.repeat(k<10)+k:'In',x(k),29,18,k===focus?blue:muted,'center',2)
   if(k>0)line([[x(k),56],[x(k),372]],k===focus?blue+'6b':rule,1,[3,6])
 }
 const main=[],dots=[]
 let trail=[nodes[0]]
 for(let k=1;k<=n;k++){
   const newer=[]
   for(const v of nodes){
     const pair=outcomes(v.state,setting(n-k))
     for(const c of ['A','B']){
       const w=pair[c],l=v.l+c,loc=[x(k),y(k,newer.length)],isActive=choices.startsWith(l)
       const child={state:w,l,loc,p:v.p*w.p,log:v.log+Math.log10(w.p)}
       const C=c==='A'?orange:blue
       if(isActive){main.push([v.loc,loc,C,k]);trail.push(child)}
       if(!isActive||s.drawing&&k>focus)wire(g,v.loc,loc,c==='A'?'#edc5b8':'#a1caca',k>6?.59:k>4?1.3:2.0)
       newer.push(child)
       if(k<6||v===trail[k-1]||isActive)dots.push([child,C,isActive&&(!s.drawing||k<=focus),k])
     }
   }
   nodes=newer
 }
 for(const [p,q,c,k] of main)if(!s.drawing||k<=focus)wire(g,p,q,c,k<=focus?4.6:2.7)
 for(const [{loc:[px,py],state,l,log,p},C,active,k] of dots){
   if(k<=4||active)circle(px,py,k===focus&&active?9:active?6:3.7,C,bg,1.9)
   if((k<=3&&n<=5)||active&&k<6){
    const sh=py<76?21:-18
    label(l.at(-1),px,py+sh,17,C,'center',0,625)
   }
   const ht=k<4?21:k===4?11:7
   hit(px-20,py-ht,40,2*ht,l+'   ·   '+(log<-3?sci(p):percent(p))+'\nQubit guess   '+percent((1+bias(state))/2),{path:l})
 }
 const step=trail[focus]
 circle(...step.loc,16,'',ink,1.5)
 circle(...trail[0].loc,7,ink,bg,2)
 const walked=smooth(s.progress,0,.67)*n
 let j=Math.min(n-1,Math.floor(walked)),a=main[j],v=smooth(walked-j)
 if(s.running&&!s.drawing&&walked<n)circle(mix(a[0][0],a[1][0],v*(1.5-v*1.5+v*v)),mix(a[0][1],a[1][1],v*v*(3-2*v)),8,ink,'white',2)
 line([[28,397],[W-28,397]],rule)
 const pathText=step.l,gray=mobile?17:18
 label('History',38,431,gray,muted,'left')
 label(pathText,38,478,26,ink,'left',2,500,W*.31-22)
 label('Probability',W*.395,431,gray,muted,'left')
 label(step.log<-3?sci(step.p):percent(step.p),W*.395,478,mobile?22:28,blue,'left',2)
 label('Qubit guess',W-38,431,gray,muted,'right')
 label(percent((1+bias(step.state))/2),W-38,478,mobile?23:28,ink,'right',2)
}

function named(n) {
 const d=denom(n)
 if(n<=5)return d.toLocaleString('en-US')
 return sci(Number(d),3)
}
export function square(g,s){
 const {ctx,W,H,mobile,label,rect,line,circle,arrow,hit}=g
 const n=s.n, prev=n-1, stop=Z(prev), f=stop/(1+2*stop)
 const l=41,R=W-41, size=mobile?19:21
 label('New first call',l,46,size,ink,'left',0,600)
 label('P(equal) = '+(f<.001?sci(f):percent(f)),R,46,size,red,'right',2)
 function segment(y,value,suffix=false){
   rect(l,y,R-l,42,'#e1efee','',3)
   const wid=(R-l)*value
   if(wid>=1.7)rect(l,y,wid,42,orange,'',2)
   else line([[l+1,y],[l+1,y+42]],orange,2)
   if(wid>110)label(!suffix?'Equal':n===1?'Guess':n===2?'Equal':'All equal',l+wid/2,y+21,size-1,'white','center',0,580)
   if(R-l-wid>108)label(suffix&&n>2?'At least one disagreement':'Opposite signs',l+wid+(R-l-wid)/2,y+21,size-1,blue)
   return l+Math.max(wid,1)
 }
 const p=segment(74,f)
 const phase=s.running?s.progress*1.7:1
 let z=smooth(phase,.03,.65)
 ctx.beginPath();ctx.moveTo(l,116);ctx.lineTo(p,116);ctx.lineTo(mix(p,R,z),235);ctx.lineTo(l,235);ctx.fillStyle='#f9e7dc';ctx.fill()
 line([[l,117],[l,235]],orange,1.25);line([[p,116],[mix(p,R,z),235]],orange,1.25,[6,4])
 g.dim(z,()=>{
   label('Magnified',l+15,208,20,red,'left',1,550)
   if(n>1)label('Remaining '+prev+(prev===1?' call':' calls'),R,144,size,ink,'right',0,590)
   else label('No calls left',R,144,size,ink,'right',0,590)
   if(n>1)label('P(all equal) = '+(stop<.001?sci(stop):percent(stop)),R,173,size-2,red,'right',2)
   segment(235,stop,true)
 })
 if(s.running&&z<.99)circle(mix(p,R,z),235,5,orange,'white')
 label('Chance of needing a guess after '+n+(n===1?' call':' calls'),W/2,345,mobile?23:25,muted,'center',1)
 const num=n<6?'1 in '+named(n):sci(Z(n),4)
 label(num,W/2,403,mobile?48:57,ink,'center',1,565)
 for(let j=1;j<=10;j++){
   const dx=W/11,px=dx*j
   if(j<10)line([[px,488],[px+dx,488]],j<n?orange:rule,1.7)
   circle(px,488,j===n?21:16,j===n?orange:bg,j<n?orange:rule,1.3)
   label(''+j,px,488,17,j===n?'#fff':j<n?red:muted,'center',2)
   hit(px-22,465,44,46,j+' calls · '+sci(Z(j)),{n:j})
 }
}
