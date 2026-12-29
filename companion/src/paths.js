import {clamp,Z,reducedHistory,denom,factor} from './model.js'
import {ink,muted,rule,blue,orange,red,bg,sci,percent,mix,smooth} from './ink.js'
const ratio=n=>n<=5?'1 / '+denom(n).toLocaleString('en-US'):sci(Z(n),2)
const pair=(x,s,a,b)=>[x,mix(a,b,s)]
function cable(g,a,b,c,width,dash=[]){
 const d=(a[0]+b[0])/2
 g.ctx.beginPath();g.ctx.moveTo(...a)
 g.ctx.bezierCurveTo(d,a[1],d,b[1],b[0],b[1])
 g.stroke(c,width,dash)
}
export function fold(g,p){
 const {W,H,label,circle,line,hit,mobile,dim}=g
 const n=p.n,focus=(p.letters||'B').padEnd(n,'A'),left=mobile?36:61,R=W-(mobile?132:185)
 const progress=p.merge&&p.running?smooth(p.progress,.04,.6):p.fold
 const pos=i=>left+(R-left)*i/n
 const local=i=>smooth(progress,.19*(n-i)/n,.75+.25*(n-i)/n)
 const loc=(i,k)=>i===0?[left,224]:pair(pos(i),local(i),62+330*(.5+k)/2**i,k===0?113:331)
 const step=focus.split('').reduce((l,v)=>[...l,l.at(-1)*2+Number(v==='B')],[0])
 label('In',left,30,19,muted,'center',2)
 for(let i=1;i<=n;i++){
   const x=pos(i),r=reducedHistory(n,i)
   label(n<=4?'Call '+i:i,x,30,n>6?16:20,muted,'center',0,510)
   line([[x,58],[x,393]],rule,1.1,[4,6])
   const k=local(i)
   if(k<1)dim(1-k,()=>{
     for(let j=0;j<2**i;j++){
       const from=loc(i-1,j>>1),to=loc(i,j)
       cable(g,from,to,j===0?'#85bec3':'#dfab96',i>6?.75:2.2)
       if(i<=5)circle(...to,i<5?4:3,j===0?blue:orange,bg,1)
       const letters=j.toString(2).padStart(i,'0').replaceAll('0','A').replaceAll('1','B')
       if(i===n&&n<=4||n<=3){
         const side=i===n
         label(letters,x+(side?22:0),to[1]+(side?0:-20),i===4?15:19,j===0?blue:ink,side?'left':'center',2)
         hit(x-12,to[1]-13,side?100:24,26,letters+'  ·  '+(j===0?'50%':percent(r.accuracy)),{prefix:letters})
       }
     }
   })
   if(k>0)dim(k,()=>{
     const a=loc(i,0),b=loc(i,1)
     cable(g,loc(i-1,0),a,blue,3)
     cable(g,loc(i-1,0),b,orange,2.8,[5,5])
     if(i>1)cable(g,loc(i-1,1),b,orange,3.4)
     if(n<=4){
       const x0=(pos(i-1)+x)/2
       label('A',x0,i===1?119:91,19,blue,'center',2)
       label('B',x0,i===1?324:245,19,red,'center',2)
       if(i>1)label('A or B',x0,308,17,red,'center',2)
     }
     circle(...a,8,blue,bg,2)
     circle(...b,8,orange,bg,2)
     if(n<6){
       label(r.accuracy===1?'100%':percent(r.accuracy,1),x,b[1]+39,mobile?18:21,red,'center',2)
       label('50%',x,a[1]+37,mobile?18:21,blue,'center',2)
     }
     if(k>.85){
       hit(x-14,a[1]-14,28,38,'Still guessing  ·  50%',{prefix:'A'.repeat(i)})
       hit(x-14,b[1]-14,28,38,'Phase stored  ·  '+percent(r.accuracy),{prefix:'A'.repeat(i-1)+'B'})
     }
   })
 }
 if(progress>.25)dim(smooth(progress,.25,.86),()=>{
   const end=R+21
   label('All equal',end,113,mobile?21:24,blue,'left',1,560)
   label('Any B',end,331,mobile?21:24,red,'left',1,560)
 })
 for(let i=1;i<=n;i++){
   const a=loc(i-1,step[i-1]),b=loc(i,step[i])
   cable(g,a,b,step[i]?orange:blue,5)
   circle(...b,7,step[i]?orange:blue,bg,1.6)
 }
 circle(left,224,8,ink,bg,2)
 circle(...loc(n,step[n]),13,'',ink,1.8)
 line([[22,416],[W-22,416]],rule,1.3)
 const end=W-29
 label('All agreements',32,451,20,muted,'left')
 label(ratio(n),32,491,mobile?27:31,blue,'left',2,500,W*.4)
 label('Histories with a disagreement',end,451,20,muted,'right',0,475,W*.53)
 label((2**n-1).toLocaleString('en-US')+' of '+(2**n).toLocaleString('en-US'),end,491,mobile?27:31,ink,'right',2)
}

// The second area uses the conditional probability given the first draw.
export function area(g,p){
 const {W,H,mobile,ctx,label,line,dim,rect,circle,hit}=g
 const {oldDen,firstDen,previous,first}=factor(p.n)
 const x=mobile?25:54,y=129,D=mobile?261:305,L=x+D
 const cx=mobile?493:709,cy=y+D/2,box=mobile?184:222
 const stage=p.stage??2
 const a=stage>=1?(p.running&&stage===1?smooth(p.progress,.01,.41):1):0
 const z=stage===2?(p.running?smooth(p.progress,.03,.45):1):0
 const b=W/2+2,unit=Math.min((W-120)/p.n,91)
 const pretty=(d,f)=>d<=9999999n?'1/'+d.toLocaleString('en-US'):sci(f,2)
 const sx=i=>b+(i-(p.n-1)/2)*unit
 const fs=mobile?19:22
 const oldX=(sx(1)+sx(p.n-1))/2,oldName=(p.n-1)+' old call'+(p.n>2?'s':'')
 for(let i=0;i<p.n;i++) {
   const nx=sx(i)
   dim(i===0?a:1,()=>{
     if(i<p.n-1)line([[nx+21,45],[nx+unit-21,45]],ink,1.9)
     const dy=i?0:Math.round(-33*(1-a))
     rect(nx-19,23+dy,38,44,i?bg:'#e5f4f4',i?orange:blue,4,2)
     circle(nx,38+dy,3.6,i?orange:blue)
     circle(nx,52+dy,3.6,i?orange:blue)
   })
 }
 dim(a,()=>label('New',sx(0),91,18,blue,'center',0,570))
 label(oldName,oldX,91,18,muted,'center',0,520)
 function grid(left,top,size,amplify){
   const dy=Math.min(1,previous*amplify)*size,dx=Math.min(1,first*amplify)*size
   rect(left,top,size,size,'#f0f5f4',rule,0,1.5)
   for(let j=1;j<10;j++){
    const u=size*j/10
    line([[left+u,top],[left+u,top+size]],'#d3dfde',1)
    line([[left,top+u],[left+size,top+u]],'#d3dfde',1)
   }
   // When a strip is subpixel the coloured hairline indicates its edge.
   rect(left,top,size,dy,orange+'6d')
   line([[left,top+dy],[left+size,top+dy]],orange,1.65)
   dim(a,()=>{
     rect(left,top,dx,size,blue+'61')
     line([[left+dx,top],[left+dx,top+size]],blue,1.65)
     rect(left,top,dx,dy,ink)
   })
 }
 // The corner in the upper right is reflected to face its enlargement.
 ctx.save();ctx.translate(2*x+D,0);ctx.scale(-1,1);grid(x,y,D,1);ctx.restore()
 const zoom=Math.max(1,.45/previous)
 const start=1/zoom
 dim(z,()=>{
   const tx=cx-box/2,ty=cy-box/2
   line([[L-D*start,y],[tx,ty]],'#849da2',1.45,[4,5])
   line([[L,y+D*start],[tx,ty+box]],'#849da2',1.45,[4,5])
   circle(L,y,6,ink,bg,1.8)
   ctx.save();ctx.translate(2*cx,0);ctx.scale(-1,1)
   grid(tx,ty,box,zoom);ctx.restore()
   line([[cx+box*.50,ty-6],[cx+box*.50,ty-13],[cx+box*(.5-first*zoom),ty-13],[cx+box*(.5-first*zoom),ty-6]],blue,1.75)
   label(pretty(firstDen,first),cx+box*.28,ty-29,fs,blue,'center',2)
   line([[tx+box+7,ty],[tx+box+14,ty],[tx+box+14,ty+box*.45],[tx+box+7,ty+box*.45]],orange,1.75)
   const txt=pretty(oldDen,previous)
   ctx.save();ctx.translate(tx+box+31,ty+box*.225);ctx.rotate(-Math.PI/2)
   label(txt,0,0,fs-1,red,'center',2,500,box*.77);ctx.restore()
   label('Magnified corner',cx,ty+box+27,fs,muted,'center',1,540)
 })
 dim(1-z,()=>{
   label('Old sequence',cx,cy-81,fs,muted)
   label(pretty(oldDen,previous),cx,cy-37,mobile?31:39,red,'center',2)
   dim(a,()=>{
    label('New first call',cx,cy+31,fs,muted)
    label(pretty(firstDen,first),cx,cy+75,mobile?31:39,blue,'center',2)
   })
 })
 label('All possible runs',x+D/2,y+D+27,fs,muted,'center',1,540)
 line([[25,477],[W-25,477]],rule,1.4)
 label(stage===2?'All agreements':'Original risk of guessing',25,505,fs,ink,'left',0,510)
 label(ratio(stage===2?p.n:p.n-1),W-25,505,mobile?23:27,stage===2?ink:red,'right',2)
}
