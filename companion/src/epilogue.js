import {apparatus} from './apparatus.js'
import {ink,blue,orange,red,muted,rule,bg,violet,mix,smooth,percent} from './ink.js'
import {optimal} from './model.js'
import {points,near} from './comparison.js'

const order=['Z first','X first'],colors=[blue,violet]
const signs=['+','−']
const accuracy=1-optimal.e
const joint=(i,k,l)=>((k^l)===i?accuracy:optimal.e)/2
export const signLostAt=5.6
export function signMode(s){
 return s.cue==='erase'&&s.time>=signLostAt
}
function report(g,s){
 const {W,H,label,circle,ctx,mobile,line,dim}=g
 const t=s.running?s.time:10
 const minus=t>=6.3&&t<9.35
 const phase=.055+.46*smooth(t,.1,2.55)
 const visible=smooth(t,1.95,2.48),sign=signs[Number(minus)]
 const width=mobile?658:778,l=(W-width)/2,k=width/1000,top=mobile?38:-6
 ctx.save()
 ctx.translate(l,top);ctx.scale(k,k)
 apparatus({...g,W:1000,mobile:false},{...s,time:t,phase,letter:'B',inset:true,sign,minimal:true,unread:!visible,keepSigns:true})
 ctx.restore()
 const mx=l+883*k,my=top+202*k
 const fs=mobile?22:23
 label('Second call',W/2,mobile?34:27,fs+6,ink,'center',1,530)
 label('Final report',mx,my-90,fs-2,ink,'center',0,550)
 line([[mx,my-70],[mx,my-45]],muted,1.45)
 const rise=smooth(t,2.6,3.5)
 dim(rise,()=>{
   const r=k*53
   g.rect(mx-r,my-r*.79,r*2,1.58*r,'',orange,7,4)
   const x=mx-r+3,y=my-r*.79-3
   line([[x,y],[x-21,y-22],[x-38,y-22]],red,1.9)
   circle(x,y,3.5,orange)
   label('j',x-48,y-25,33,red,'right',3)
 })
 line([[26,399],[W-26,399]],rule,1.3)
 line([[W/2,423],[W/2,H-18]],rule,1.3)
 for(let j=0;j<2;j++){
   const x=W*(.25+.5*j)
   label(j?'First sign  j':'Agreement bit',x,435,fs,muted,'center',0,500)
   const v=j?sign:'Opposite'
   label(visible?v:'···',x,487,j?50:38,j?red:ink,'center',j?2:1,550)
 }
}

function ribbon(g,x0,y0,x1,y1,w,c,u){
 const {ctx,circle}=g,mid=(x0+x1)/2
 ctx.beginPath()
 ctx.moveTo(x0,y0)
 ctx.bezierCurveTo(mid,y0,mid,y1,x1,y1)
 g.stroke(bg,w+3)
 g.stroke(c,w)
 if(u==null||w<6)return
 const q=1-u,x=q*q*q*x0+3*q*u*mid+u*u*u*x1,y=mix(y0,y1,u*u*(3-2*u))
 circle(x,y,5.4,bg+'ec')
}
function paths(g,s){
 const {W,label,dim,line,circle,mobile}=g
 const erase=s.cue==='erase',t=s.running?s.time:12
 const reveal=erase?1:smooth(t,.1,2.9)
 const fold=erase?(s.running?smooth(t,signLostAt-1.45,signLostAt+1.45):Number(signMode(s))):0
 const jam=signMode(s)
 const fs=mobile?21:23,cx=W/2
 line([[cx,32],[cx,385]],rule,1.2)
 for(let i=0;i<2;i++){
   const center=(.5+i)*cx,l=center-cx*.313,r=center+cx*.313
   const c=colors[i],y1=151,y2=295,y0=(y1+y2)/2
   const Y=[y1,y2],radius=mobile?22:25,sw=mobile?33:42
   label(order[i],center,34,35,c,'center',1,540)
   label('Detector j',l,87,fs,muted,'center',0,510)
   label('Qubit x',r,87,fs,muted,'center',0,510)
   const level=fold===1?'#52676f':c
   // Each setting has two paths with mass (1-P2)/2 and two with P2/2.
   // Once j is hidden, the two contributions at each x must be added.
   dim((1-fold)*reveal,()=>{
    for(const major of [false,true]){
     for(let k=0;k<2;k++){
      const out=major?k^i:1^(k^i)
      const w=sw*2*joint(i,k,out)
      const phase=s.running?((t*.43+.51*k)%1):null
      ribbon(g,l,mix(Y[k],y0,fold),r,Y[out],w,c,phase)
     }
    }
   })
   if(fold>0)dim(fold,()=>{
    for(let k=0;k<2;k++)ribbon(g,l,y0,r,Y[k],sw,'#72888e',s.running?(t*.43+.51*k)%1:null)
   })
   for(let k=0;k<2;k++){
     const yy=mix(Y[k],y0,fold)
     dim(1-smooth(fold,.04,.46),()=>{
       circle(l,yy,radius,bg,c,2.4)
       label(signs[k],l,yy,33,ink,'center',2,580)
       if(fold<.12)label('50%',l,Y[k]+radius+20,fs-2,muted,'center',2)
     })
     circle(r,Y[k],radius,bg,level,2.4)
     label(signs[k],r,Y[k],33,ink,'center',2,580)
     label('50%',r,Y[k]+radius+20,fs-2,muted,'center',2)
   }
   if(fold>.5)dim(smooth(fold,.5,.88),()=>{
     circle(l,y0,radius,bg,muted,2.4)
     label('?',l,y0,29,muted,'center',2,550)
     label('Withheld',l,y0+radius+21,fs-2,muted)
   })
   const hidden=fold>=.5
   const phrase=hidden?'Same odds':(i?'Opposite ':'Match ')+percent(accuracy,1)
   dim(hidden?smooth(fold,.5,.9):(1-smooth(fold,.05,.5))*reveal,()=>{
     label(phrase,center,379,fs+2,hidden?muted:c,'center',0,570)
   })
 }
 line([[22,411],[W-22,411]],rule,1.4)
 const lhs=jam?'Agreement bit only':'Full detector report'
 const txt=jam?'50%':percent(accuracy,2)
 label(lhs,32,451,fs+1,ink,'left',0,540)
 label('Best guessing accuracy',32,490,fs-1,muted,'left',0,460)
 dim(erase?1:smooth(t,1.8,3.1),()=>label(txt,W-31,469,mobile?55:63,jam?ink:blue,'right',1,570))
}
export function storyPoint(s){
 return near(s.running?mix(50,s.backup,smooth(s.time,.95,7.8)):s.backup)
}
function backupChart(g,s){
 const {W,H,label,line,circle,dim,mobile,hit}=g
 const [backup,cost]=storyPoint(s),left=mobile?88:96,right=W-36,top=137,bottom=H-87
 const x=b=>mix(left,right,(b-50)/36),y=e=>mix(bottom,top,(e-2.5)/2)
 const fs=mobile?19:21
 label('Accuracy without sign',32,26,fs+1,muted,'left',0,510)
 label('Error with sign',W-32,26,fs+1,muted,'right',0,510)
 label(+backup.toFixed(1)+'%',32,75,mobile?37:41,ink,'left',2,520)
 label(cost.toFixed(5)+'%',W-32,75,mobile?37:41,red,'right',2,520)
 line([[27,111],[W-27,111]],rule,1.25)
 for(let i=2.5;i<=4.5;i+=.5){
  line([[left,y(i)],[right,y(i)]],rule,1.2)
  label(i.toFixed(1)+'%',left-12,y(i),fs-1,muted,'right',2)
 }
 for(let i=50;i<=85;i+=5)label(i+'%',x(i),bottom+28,fs-1,muted,'center',2)
 const pt=[x(backup),y(cost)]
 line(points.map(([b,e])=>[x(b),y(e)]),'#a4c5c8',3)
 const passed=points.filter(([b])=>b<=backup).map(([b,e])=>[x(b),y(e)])
 if(passed.length>1)line(passed,blue,4)
 line([[pt[0],bottom],pt,[left,pt[1]]],orange,1.9,[5,6])
 if(backup>53){
   circle(left,y(points[0][1]),5,blue,bg,1.5)
   line([[left,y(points[0][1])],[pt[0],y(points[0][1])]],blue+'92',1.5,[3,6])
 }
 if(backup>=70){
   const f=smooth(backup,70,80),v=Math.round((cost/points[0][1]-1)*100)
   dim(f,()=>{
    const a=pt[0]+16,b=y(points[0][1])
    line([[a-5,b],[a+5,b]],red,1.6)
    line([[a-5,pt[1]],[a+5,pt[1]]],red,1.6)
    line([[a,b],[a,pt[1]]],red,1.6)
    label('+'+v+'%',a+9,(pt[1]+b)/2,fs-1,red,'left',2,510,W-a-11)
   })
 }
 circle(...pt,16,orange+'2b')
 circle(...pt,8,orange,bg,2)
 label('Required accuracy when the sign is lost',W/2,H-18,mobile?23:26,ink,'center',1,505)
 hit(left-5,top-14,right-left+10,bottom-top+29,'',{curve:true,a:left,R:right})
}
export function signStory(g,s){
 if(s.cue==='report')return report(g,s)
 if(s.cue==='insurance')return backupChart(g,s)
 paths(g,s)
}
