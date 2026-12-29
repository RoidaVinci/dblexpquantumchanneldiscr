import {createRequire} from 'node:module'
import {mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
import {film,length} from '../src/story.js'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
mkdirSync('shots',{recursive:true})
try{
 const page=await browser.newPage({viewport:{width:1260,height:780},offline:!process.env.PAGE_URL})
 const errors=[]
 page.on('pageerror',e=>errors.push(e.message))
 await page.addInitScript(()=>{
  const callbacks=new Map()
  let id=0,now
  window.requestAnimationFrame=cb=>{callbacks.set(++id,cb);return id}
  window.cancelAnimationFrame=n=>callbacks.delete(n)
  window.frame=(delta)=>{
   now=(now??performance.now())+delta
   const list=[...callbacks.values()]
   callbacks.clear()
   for(const cb of list)cb(now)
  }
  window.trace=[]
  const prototype=CanvasRenderingContext2D.prototype,put=prototype.fillText,clear=prototype.clearRect
  prototype.clearRect=function(...a){if(this.canvas.id==='scene')window.trace=[];return clear.apply(this,a)}
  prototype.fillText=function(...a){if(this.canvas.id==='scene')window.trace.push(String(a[0]));return put.apply(this,a)}
 })
 await page.goto(process.env.PAGE_URL||new URL('../dist/Quantum_Feedback.html',import.meta.url).href)
 await page.evaluate(async()=>{
  await document.fonts.ready
  document.querySelector('#rate').value='2'
  document.querySelector('#play').click()
 })
 const active=new Set()
 let last=-1
 const shots=new Set([3,6,62,103,111,143,148,184,194,207,241,247,253,277])
 for(let k=0;k<=length+1;k++){
  const [t,h,trace]=await page.evaluate(()=>{
   for(let j=0;j<3;j++)window.frame(167)
   return [+document.querySelector('#scrub').value,document.querySelector('#headline').textContent,window.trace]
  })
  const item=film.find(f=>f.title===h)
  assert.ok(item)
  assert.ok(t>=last&&t>=item.start-.05&&t<=item.end+.05)
  last=t;active.add(h)
  if(t-item.start>item.duration*.7){
   const target={4:'74.21%',5:'93.30%',6:'100%',7:'100%',8:'50%',9:'100%'}[item.i]
   if(target)assert.equal(trace.at(-1),target,'Call accuracy at '+t)
   if(item.i===20)assert.ok(trace.includes('≈ 1024'))
  }
  if(shots.has(k))await page.screenshot({path:'shots/film-'+k+'.png',fullPage:true})
 }
 assert.equal(active.size,film.length)
 assert.equal(last,length)
 assert.deepEqual(errors,[])
 assert.equal(await page.locator('#play').getAttribute('aria-label'),'Replay')
 console.log('Continuous playback passed for '+active.size+' scenes through '+length+' seconds.')
}finally{await browser.close()}
