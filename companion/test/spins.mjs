import {createRequire} from 'node:module'
import assert from 'node:assert/strict'
import {mkdirSync} from 'node:fs'
import {film} from '../src/story.js'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const root=process.env.PAGE_URL||new URL('../dist/Quantum_Feedback.html',import.meta.url).href
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
mkdirSync('shots',{recursive:true})
try{
 for(const width of [1440,768,390,320]){
  const p=await browser.newPage({viewport:{width,height:width>800?900:844},offline:!process.env.PAGE_URL})
  const issues=[]
  p.on('pageerror',e=>issues.push(e.message))
  p.setDefaultTimeout(3000)
  // The drawing helper translates to each arrow tip before filling it.
  // Record that translation in local coordinates for each sphere.
  await p.addInitScript(()=>{
    const proto=CanvasRenderingContext2D.prototype
    const {translate,fill,clearRect,arc}=proto
    proto.clearRect=function(...args){
      if(this.canvas.id==='scene')window.frameData={small:[],large:[],dots:0}
      return clearRect.apply(this,args)
    }
    proto.arc=function(...args){
      if(this.canvas.id==='scene'&&args[2]===5.4&&this.globalAlpha>.9)window.frameData.dots++
      return arc.apply(this,args)
    }
    proto.translate=function(x,y){this.lastStart=[x,y];return translate.call(this,x,y)}
    proto.fill=function(...args){
      if(this.canvas.id==='scene'&&this.lastStart&&['#077c8b','#7461a1','#152832'].includes(this.fillStyle)){
        const kind=Math.abs(this.lineWidth-4.1)<1e-5?'small':this.lineWidth===5.5?'large':null
        if(kind){
          const r=kind==='small'?36*1.28:208
          window.frameData[kind].push([this.fillStyle,...this.lastStart.map(x=>x/r)])
        }
      }
      this.lastStart=null
      return fill.apply(this,args)
    }
  })
  await p.goto(root+'#memory')
  await p.evaluate(()=>document.fonts.ready)
  const click=s=>p.locator(s).first().click()
  const set=i=>p.locator('#scrub').evaluate((el,time)=>{el.value=time;el.dispatchEvent(new Event('input',{bubbles:true}))},film[i].start)
  async function verify(n){
   const {small,large,dots}=await p.evaluate(()=>window.frameData)
   assert.equal(dots,2,'two unpolarized inputs')
   assert.equal(small.length,n,JSON.stringify(small))
   assert.equal(large.length,n,JSON.stringify(large))
   for(const [k,[color,x,y]] of small.entries()){
     assert.equal(large[k][0],color)
     assert.ok(Math.hypot(large[k][1]-x,large[k][2]-y)<1e-10)
   }
   return small
  }
  assert.equal(await p.locator('#headline').textContent(),film[5].title)
  const original=await verify(2)
  await p.screenshot({path:'shots/spins-'+width+'.png',fullPage:true})
  await click('#jump')
  await click('[data-key=states][data-val=sphere]')
  await p.locator('#scene').focus()
  await p.keyboard.press('ArrowRight')
  await p.keyboard.press('ArrowUp')
  await click('[data-key=states][data-val=path]')
  const rotated=await verify(2)
  assert.notDeepEqual(rotated,original)
  await click('[data-key=dephase]')
  await verify(1)
  await click('[data-key=index][data-val="2"]')
  await verify(0)
  await click('[data-section="0"]')
  assert.equal((await p.evaluate(()=>window.frameData)).small.length,0)
  await click('[data-section="1"]')
  await click('[data-key=letter][data-val=B]')
  await verify(2)
  await click('#jump')
  for(const [i,n] of [[3,1],[4,2],[5,2],[6,2],[8,0],[9,2]]){
   await set(i)
   await verify(n)
  }
  await click('#home')
  await click('#play')
  await p.evaluate(()=>{
    const el=document.getElementById('scrub')
    el.value='5.2'
    el.dispatchEvent(new Event('input',{bubbles:true}))
    document.getElementById('jump').click()
  })
  assert.equal(await p.locator('[data-range=n]').inputValue(),'3')
  assert.equal(await p.locator('[data-key=index][aria-pressed=true]').getAttribute('data-val'),'0')
  assert.deepEqual(issues,[])
  console.log(width+'px aligned projections, input centers, camera rotation, dephasing and restoration passed')
  await p.close()
 }
}finally{await browser.close()}
