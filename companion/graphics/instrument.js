// Build-time Three.js model. The projected anchors drive the live canvas.
import * as T from 'three'
import {RoundedBoxGeometry} from 'three/examples/jsm/geometries/RoundedBoxGeometry.js'
const {PI,sin,cos}=Math, V=T.Vector3
const scene=new T.Scene(), w=12.5, h=7.05, camera=new T.OrthographicCamera(-w/2,w/2,h/2,-h/2,.1,80)
const aim=new V(.02,.61,.53)
camera.position.set(6.7,11.6,19).add(aim)
camera.lookAt(aim);camera.updateMatrixWorld()
const anchors={}
function mark(key,x,y,z){
 let p=new V(x,y,z).project(camera)
 anchors[key]=[(p.x+1)*500,(1-p.y)*500*h/w]
}
const view=new T.WebGLRenderer({alpha:true,antialias:true,preserveDrawingBuffer:true})
view.setSize(2400,Math.round(2400*h/w))
view.shadowMap.enabled=true
view.shadowMap.type=T.PCFSoftShadowMap
view.outputColorSpace=T.SRGBColorSpace
view.toneMapping=T.ACESFilmicToneMapping;view.toneMappingExposure=1.13
view.setClearColor(0xfdfdfb,0)
function env(){
 const c=document.createElement('canvas')
 c.width=1024;c.height=512
 const ctx=c.getContext('2d'),g=ctx.createLinearGradient(0,0,0,512)
 for(const [s,l] of [[0,'#f6fdff'],[.41,'#8fa3af'],[.48,'#344f62'],[.57,'#bacad0'],[1,'#ffffff']])g.addColorStop(s,l)
 ctx.fillStyle=g;ctx.fillRect(0,0,1024,512)
 for(const [x,y,dx,dy] of [[15,110,280,122],[350,120,45,172],[510,68,242,130],[805,136,100,213],[942,120,40,94]]){
 ctx.fillStyle='#fff';ctx.fillRect(x,y,dx,dy)}
 const map=new T.CanvasTexture(c);map.mapping=T.EquirectangularReflectionMapping;map.colorSpace=T.SRGBColorSpace
 scene.environment=map;scene.environmentIntensity=.78
}
env()
const key=new T.DirectionalLight('#fffbf3',2.15)
key.position.set(-4,8,4)
key.castShadow=true;key.shadow.mapSize.set(2048,2048)
Object.assign(key.shadow.camera,{left:-8,right:8,bottom:-8,top:8,near:.5,far:32})
key.shadow.bias=-.00014;key.shadow.normalBias=.009;key.shadow.radius=4
const rim=new T.DirectionalLight('#d9f5ff',1.7);rim.position.set(2,4,-6)
scene.add(key,rim,new T.HemisphereLight('#d9f4ff','#ffecea',.6))
function coat(color,metalness=.2,roughness=.31,opt={}){return new T.MeshStandardMaterial({color,metalness,roughness,...opt})}
const porcelain=coat('#edf3f1',.34,.35),edge=coat('#b5c3c8',.72,.32),rimMetal=coat('#bac6ce',.96,.18)
const dark=coat('#162b39',.46,.31), slate=coat('#40515d',.65,.31),inside=coat('#101f2a',.12,.35),copper=coat('#d26932',.82,.21),gold=coat('#ffa05a',.84,.19)
const teal=coat('#008992',.48,.23),tg=coat('#65dedd',.35,.2,{emissive:'#078787'}), orange=coat('#ed522c',.42,.22)
const grp=(p,x,y,z)=>{let g=new T.Group();g.position.set(x,y,z);p.add(g);return g}
function mesh(p,geo,mat,x,y,z){
 const m=new T.Mesh(geo,mat)
 m.position.set(x,y,z);p.add(m);m.castShadow=true;m.receiveShadow=true;return m
}
function cube(p,x,y,z,a,b,c,mat,r=.03){
 return mesh(p,r?new RoundedBoxGeometry(a,b,c,2,r):new T.BoxGeometry(a,b,c),mat,x,y,z)
}
function cyl(p,x,y,z,R,H,mat,ax='y',R2=R){
 const m=mesh(p,new T.CylinderGeometry(R2,R,H,64),mat,x,y,z)
 if(ax==='x')m.rotation.z=-PI/2;if(ax==='z')m.rotation.x=PI/2;return m
}
function ring(p,x,y,z,r,rt,mat,ax='y'){
 const m=mesh(p,new T.TorusGeometry(r,rt,12,80),mat,x,y,z)
 if(ax==='y')m.rotation.x=PI/2;if(ax==='x')m.rotation.y=PI/2;return m
}
function bead(p,x,y,z,r,mat){return mesh(p,new T.SphereGeometry(r,64,40),mat,x,y,z)}
function line(p,pts,r,mat,round=.4){
 return mesh(p,new T.TubeGeometry(new T.CatmullRomCurve3(pts.map(t=>new V(...t)),false,'catmullrom',round),Math.max(32,pts.length*6),r,10,false),mat,0,0,0)
}
function contact(p,x,y,z,a,b,strength=.55){
 const c=document.createElement('canvas');c.width=c.height=128
 const ctx=c.getContext('2d'),g=ctx.createRadialGradient(64,64,0,64,64,64)
 for(const [t,opacity] of [[0,strength],[.5,strength*.52],[.84,.04],[1,0]])g.addColorStop(t,'rgba(8,35,52,'+opacity+')')
 ctx.fillStyle=g;ctx.fillRect(0,0,128,128)
 const v=mesh(p,new T.PlaneGeometry(a,b),new T.MeshBasicMaterial({map:new T.CanvasTexture(c),transparent:true,depthWrite:false,toneMapped:false}),x,y,z)
 v.rotation.x=-PI/2;v.castShadow=false
}
function bolt(p,x,y,z,r=.046){
 cyl(p,x,y,z,r,.018,slate)
 const head=cube(p,x,y+.01,z,r*1.45,.009,r*.27,edge,.003);head.rotation.y=x+z
}
function engraving(p,x,y,z,s,color='#eafffd',size=.27){
 const c=document.createElement('canvas');c.width=c.height=192
 const ctx=c.getContext('2d');ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle=color;ctx.font='600 136px Arial';ctx.fillText(s,96,102)
 const map=new T.CanvasTexture(c);map.colorSpace=T.SRGBColorSpace
 const text=mesh(p,new T.PlaneGeometry(size,size),new T.MeshBasicMaterial({map,transparent:true,depthWrite:false,toneMapped:false}),x,y,z)
 text.castShadow=false;return text
}
const chassis=grp(scene,0,0,0)
contact(scene,.14,.001,-.06,7.6,6.45,.44)
for(let z of [-1.69,1.69])for(let x of [-1.85,1.85]){cyl(chassis,x,.11,z,.22,.22,dark);ring(chassis,x,.12,z,.214,.014,rimMetal);contact(chassis,x,0,z,.94,.65)}
cube(chassis,0,.27,0,4.64,.25,4.45,dark,.12)
cube(chassis,0,.411,0,4.78,.12,4.52,rimMetal,.059)
cube(chassis,0,.544,0,4.79,.206,4.53,porcelain,.093)
cube(chassis,0,.653,0,4.51,.04,4.27,edge,.02)
cube(chassis,0,.673,0,4.45,.04,4.22,porcelain,.02)
for(let i=0;i<16;i++){cube(chassis,.82+i*.083,.323,2.227,.042,.095,.018,inside,.008)}
for(let x of [-2.07,2.07])for(let z of [-1.97,1.97,0])bolt(chassis,x,.697,z,.056)
for(let x of [-1.62,1.62])for(let z of [-1.95,1.95])bolt(chassis,x,.697,z)
for(const side of [-1,1]){
 const z=side*1.09
 const g=grp(chassis,0,.69,z)
 // Rails, aperture, optical path
 cube(g,0,.055,0,4.45,.115,.46,slate,.04)
 for(const i of [-1,1])cyl(g,0,.126,i*.174,.04,4.35,rimMetal,'x')
 for(const i of [-1,1]){
  const post=grp(g,i*1.68,0,0)
  cube(post,0,.17,0,.45,.21,1.05,dark,.052)
  cube(post,0,.28,0,.38,.068,.98,edge,.032)
  cube(post,0,.55,0,.214,.6,.49,slate,.045)
  for(const [dx,R,l,mat] of [[0,.39,.31,slate],[.186,.36,.095,rimMetal],[-.185,.36,.095,rimMetal],[.252,.31,.05,dark],[-.245,.32,.06,dark],[.28,.226,.055,teal],[-.28,.226,.055,teal],[.32,.15,.025,inside],[-.32,.15,.025,inside]])cyl(post,dx,.88,0,R,l,mat,'x')
  for(let k=0;k<6;k++)ring(post,-.119+k*.046,.88,0,.388,.013,dark,'x')
  ring(post,.337,.88,0,.11,.011,tg,'x')
  for(let a of [-1,1])bolt(post,0,.32,a*.372)
 }
 cyl(g,0,.88,0,.024,4.98,tg,'x')
 contact(g,0,.15,0,3,2)
 // Each collar and winding surrounds a pair of opposing pole pieces.
 cube(g,0,.14,0,2.23,.19,1.62,dark,.07)
 cube(g,0,.25,0,2.08,.08,1.51,edge,.03)
 for(let a of [-1,1])for(let b of [-1,1])bolt(g,a*.93,.293,b*.62)
 const magnet=grp(g,-side*.5,.88,0)
 if(side===-1)magnet.rotation.x=PI/2
 for(const sign of [-1,1]){
   let coil=grp(magnet,0,0,0)
   if(sign===-1)coil.rotation.x=PI
   cyl(coil,0,.357,0,.212,.328,rimMetal,'y',.457)
   cyl(coil,0,.528,0,.577,.128,dark)
   cyl(coil,0,.602,0,.58,.035,edge)
   cyl(coil,0,.81,0,.506,.414,copper)
   for(let j=0;j<10;j++)ring(coil,0,.636+j*.04,0,.516,.021,j%4===0?gold:copper)
   cyl(coil,0,1.04,0,.579,.092,dark)
   cyl(coil,0,1.092,0,.55,.034,rimMetal)
   cyl(coil,0,1.124,0,.498,.05,teal)
   cyl(coil,0,1.154,0,.424,.015,dark)
   ring(coil,0,1.163,0,.393,.008,edge)
   const char=engraving(coil,0,1.166,0,side<0?'X':'Z','#e7faf7',.59)
   char.rotation.x=-PI/2
 }
 if(side===1){
   for(let a of [-1,1]){
    cube(g,.837*a-.5,.996,0,.198,1.58,.44,slate,.047)
    cube(g,.837*a-.5,.992,0,.211,1.605,.21,edge,.05)
   }
   cube(g,-.5,1.794,0,1.85,.195,.469,slate,.047)
   for(let a of [-1,1])bolt(g,.82*a-.5,1.90,0,.053)
 }
 mark('axis'+side,-side*.5,side<0?2.27:2.78,z)
 mark('exit'+side,2.35,1.57,z)
 mark('enter'+side,-2.34,1.57,z)
 mark('spin'+side,-4.32,1.57,z)
 mark('start'+side,-5.57,1.57,z)
 mark('end'+side,3.9,1.57,z)
}
// Front return lead and the register
const M=grp(scene,-2.41,0,3.62)
contact(M,0,0,0,2.35,1.55)
for(const [y,r,s,mat] of [[.16,.78,.26,dark],[.3,.815,.06,rimMetal],[.36,.8,.08,porcelain],[.43,.69,.089,slate],[.49,.57,.03,gold]])cyl(M,0,y,0,r,s,mat)
for(let j=0;j<36;j++){
 const v=j*PI/18
 const m=cube(M,.738*sin(v),.402,.738*cos(v),.015,.009,j%3?.05:.088,dark,0)
 m.rotation.y=v
}
ring(M,0,.521,0,.52,.028,orange)
mark('memory',-2.41,1.09,3.62)
mark('foot',-2.41,.42,3.62)
mark('body',0,.3,2.1)
mark('out',4.39,1.57,0)
window.renderNow=()=>{
 view.render(scene,camera)
 return [view.domElement.toDataURL('image/png'),anchors]
}
