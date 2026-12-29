import {clamp} from './model.js'
export const ink='#152832',blue='#077c8b',pale='#dfefec',red='#d94324',orange='#ed532c',muted='#52676f',ash='#b3c3c7',rule='#d6dfe0',bg='#fdfdfb',violet='#7461a1'
export const PI=Math.PI, tau=PI*2
export const mix=(x,y,t)=>x+(y-x)*t
export const smooth=(x,start=0,end=1)=>{let v=clamp(0,(x-start)/(end-start),1);return v*v*(3-2*v)}
export const superscript=n=>(''+n).split('').map(s=>s==='-'?'⁻':'⁰¹²³⁴⁵⁶⁷⁸⁹'[+s]).join('')
export const compact=n=>n>=1e-3?+(n.toPrecision(4))+'':sci(n)
export function sci(n,d=2){
 if(n===0)return '0'
 const [mantissa,p]=n.toExponential(d).split('e')
 return mantissa+' × 10'+superscript(+p)
}
export function lower(n,d=2){
 const q=Math.floor(Math.log10(n))-d
 const v=Math.floor(n/10**q)*10**q
 return sci(v,d)
}
export function percent(n,d=2){
 if(n && (n<.0001||n>1-1e-5&&n<1-1e-14))return n<.0001?sci(n*100,1)+'%':'≈100%'
 return (100*n).toFixed(d)+'%'
}
export const series=['Inter','"Source Serif"','"Plex Mono"','KaTeX_Math']
export function drawing(canvas){
 const box=canvas.getBoundingClientRect(), mobile=box.width<536
 let W=mobile?670:1000,H=mobile?530:535
 const f=Math.min(box.width/W,box.height/H),d=Math.min(3,Math.max(2,devicePixelRatio||1))
 if(!f)return null
 if(canvas.width!==Math.round(box.width*d)||canvas.height!==Math.round(box.height*d)){
 canvas.width=Math.round(box.width*d);canvas.height=Math.round(box.height*d)
 }
 const ctx=canvas.getContext('2d')
 ctx.resetTransform();ctx.clearRect(0,0,canvas.width,canvas.height)
 const left=(box.width-f*W)/2,top=(box.height-f*H)/2
 ctx.setTransform(f*d,0,0,f*d,left*d,top*d);ctx.lineCap='round';ctx.lineJoin='round'
 let hits=[]
 function hit(x,y,w,h,desc,act){hits.push({x:left+x*f,y:top+y*f,w:w*f,h:h*f,desc,act})}
 function label(txt,x,y,size=18,color=ink,align='center',family=0,weight=480,max=Infinity){
  ctx.fillStyle=color;ctx.textBaseline='middle';ctx.textAlign=align
  ctx.font=(family===3?'italic ':'')+weight+' '+size+'px '+series[family]+',serif'
  if(Number.isFinite(max))ctx.fillText(txt,x,y,max)
  else ctx.fillText(txt,x,y)
 }
 function stroke(col,lw=1,dash=[]){ctx.setLineDash(dash);ctx.strokeStyle=col;ctx.lineWidth=lw;ctx.stroke();ctx.setLineDash([])}
 function line(pts,col=ink,lw=1.8,dash=[]){
  ctx.beginPath();pts.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y))
  stroke(col,lw,dash)
 }
 function rect(x,y,w,h,fill,bd='',r=0,lw=1){
  ctx.beginPath();ctx.roundRect(x,y,w,h,r)
  if(fill){ctx.fillStyle=fill;ctx.fill()}
  if(bd)stroke(bd,lw)
 }
 function circle(x,y,r,fill,bd='',lw=1.5){
  ctx.beginPath();ctx.arc(x,y,r,0,tau)
  if(fill){ctx.fillStyle=fill;ctx.fill()}
  if(bd) stroke(bd,lw)
 }
 function arrow(x1,y1,x2,y2,col,lw=2,head=9){
  const a=Math.atan2(y2-y1,x2-x1)
  line([[x1,y1],[x2-Math.cos(a)*head*.7,y2-Math.sin(a)*head*.7]],col,lw)
  ctx.save();ctx.translate(x2,y2);ctx.rotate(a)
  ctx.beginPath();ctx.moveTo(0,0);ctx.lineTo(-head,head*.43);ctx.lineTo(-head,-head*.43)
  ctx.fillStyle=col;ctx.fill();ctx.restore()
 }
 function dim(alpha,fn){ctx.save();ctx.globalAlpha*=alpha;fn();ctx.restore()}
 function leader(pts,txt,align='left',c=muted,sz=18){
  circle(...pts[0],3.8,c);line(pts,c,1.3)
  const [x,y]=pts.at(-1)
  label(txt,x+(align==='left'?10:-10),y,sz,c,align)
 }
 return {ctx,W,H,mobile,hits,hit,label,line,rect,circle,arrow,stroke,dim,leader,f,left,top}
}
