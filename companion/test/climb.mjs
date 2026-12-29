import {createRequire} from 'node:module'
import assert from 'node:assert/strict'
import {mkdirSync} from 'node:fs'
import {film} from '../src/story.js'
import {climbPose,factors,position} from '../src/climb.js'
import {denom} from '../src/model.js'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const cue=film.find(f=>f.view==='climb')
assert.deepEqual(factors[0],{qubit:1n,limit:1n})
for(let i=1;i<=10;i++){
 const {qubit,limit}=factors[i]
 assert.equal(qubit>limit,i>=4)
 assert.equal(limit,2n*9n**BigInt(i))
 assert.equal(qubit,denom(i))
 assert.equal(position(qubit,2n*qubit),.5)
}
assert.equal(String(factors[10].qubit).length,309)
let last=0,camera=0n
for(let i=0;i<=1500;i++){
 const {t,ceiling,step}=climbPose(i/1500)
 assert.ok(t>=last&&ceiling>=camera)
 assert.ok(step<=t+1e-8)
 assert.ok(factors[step].qubit<=ceiling)
 last=t;camera=ceiling
}
const src=process.env.PAGE_URL||new URL('../dist/Quantum_Feedback.html',import.meta.url).href
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
mkdirSync('shots',{recursive:true})
try{
 for(const w of [1360,390]){
  const page=await browser.newPage({viewport:{width:w,height:w===390?850:820},offline:!process.env.PAGE_URL})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  await page.addInitScript(()=>{
    const doc=CanvasRenderingContext2D.prototype,draw=doc.fillText,clear=doc.clearRect
    doc.clearRect=function(...a){if(this.canvas.id==='scene')window.labels=[];return clear.apply(this,a)}
    doc.fillText=function(...a){if(this.canvas.id==='scene')window.labels.push(String(a[0]));return draw.apply(this,a)}
    const callbacks=new Map()
    let call=0,now
    window.requestAnimationFrame=cb=>{callbacks.set(++call,cb);return call}
    window.cancelAnimationFrame=i=>callbacks.delete(i)
    window.frame=()=>{
      now=(now??performance.now())+100
      const funcs=Array.from(callbacks.values());callbacks.clear()
      for(const f of funcs)f(now)
    }
  })
  await page.goto(src+'#reduction')
  await page.evaluate(async()=>{await document.fonts.ready})
  const button=s=>page.locator(s).first().evaluate(el=>el.click())
  assert.equal(await page.locator('#headline').innerText(),cue.title)
  const xy=await page.locator('#plot').boundingBox()
  const pixels=new Set()
  for(const time of [1.9,5.95,7.3,8.6,8.96,9.7,11.31,11.9,13.5]){
    const {hash,txt,seconds}=await page.evaluate(({to,start})=>{
     let n=0
     while(+document.querySelector('#scrub').value<to+start-.01&&n++<55)window.frame()
     const c=document.querySelector('#scene'),ctx=c.getContext('2d'),d=ctx.getImageData(0,0,c.width,c.height).data
     let hash=0
     for(let i=0;i<d.length;i+=256)hash=(hash*17+d[i]+d[i+1]*11+d[i+3]*51)%65537231
     return {hash,txt:window.labels,seconds:+document.querySelector('#scrub').value-start}
    },{to:time,start:cue.start})
    assert.ok(Math.abs(seconds-time)<.12,'Got '+seconds+' sec, expected '+time)
    pixels.add(hash)
    await page.screenshot({path:'shots/growth-'+w+'-'+Math.round(10*time)+'.png',clip:xy})
    if(time>13)assert.ok(txt.includes('≈ 1.798 × 10³⁰⁸')&&txt.includes('≤ 6,973,568,802'))
  }
  assert.ok(pixels.size>=8)
  await button('#play')
  await page.locator('#scrub').evaluate((el,t)=>{el.value=t;el.dispatchEvent(new Event('input',{bubbles:true}))},cue.start+6)
  assert.ok((await page.evaluate(()=>window.labels)).includes('4 calls'))
  await button('#jump')
  assert.equal(await page.locator('[data-range="n"]').inputValue(),'4')
  await button('[data-key="halvingView"][data-val="halves"]')
  assert.match(await page.locator('#caption').textContent(),/One mark/)
  await button('[data-key="halvingView"][data-val="climb"]')
  await button('#recenter')
  assert.equal(+await page.locator('#scrub').inputValue(),cue.start)
  await page.evaluate(()=>{for(let i=0;i<156;i++)window.frame()})
  assert.equal(await page.locator('#headline').innerText(),'Ten calls')
  assert.deepEqual(errors,[])
  console.log(w+'px · graph, grid, playback, replay, and '+pixels.size+' distinct frames passed')
  await page.close()
 }
}finally{await browser.close()}
