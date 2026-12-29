import {createRequire} from 'node:module'
import {mkdirSync,readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {film,epilogue,length} from '../src/story.js'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
const file=process.env.PAGE_URL||new URL('../dist/Quantum_Feedback.html',import.meta.url).href
const issue=[],overflow=[]
mkdirSync('shots',{recursive:true})
const widths=process.argv.slice(2).map(Number)
try{
 const p=await browser.newPage({offline:!process.env.PAGE_URL})
 await p.addInitScript(()=>{
   const ctx=CanvasRenderingContext2D.prototype
   const clearing=ctx.clearRect,writing=ctx.fillText
   window.painted=[]
   ctx.clearRect=function(...a){if(this.canvas.id==='scene')window.painted=[];return clearing.apply(this,a)}
   ctx.fillText=function(...a){if(this.canvas.id==='scene')window.painted.push(String(a[0]));return writing.apply(this,a)}
 })
 p.setDefaultTimeout(2800)
 p.on('pageerror',e=>issue.push(e.message))
 p.on('request',r=>{if(r.url().startsWith('http')&&!r.url().startsWith(process.env.PAGE_URL||'file'))issue.push('Online request '+r.url())})
 await p.goto(file)
 await p.evaluate(async()=>{await document.fonts.ready})
 const click=selector=>p.locator(selector).first().click()
 const val=async (selector,v)=>p.locator(selector).evaluate((el,v)=>{
  el.value=v;el.dispatchEvent(new Event('input',{bubbles:true}))
 },v)
 const key=(k,v)=>click('[data-key="'+k+'"]'+(v!==undefined?'[data-val="'+v+'"]':''))
 const cue=i=>val('#scrub',film[i].start)
 const signature=()=>p.locator('#scene').evaluate(c=>{
  const ctx=c.getContext('2d'),d=ctx.getImageData(0,0,c.width,c.height).data
  let count=0,hash=0,bin=Array(6).fill(0)
  for(let y=0;y<c.height;y+=10)for(let x=0;x<c.width;x+=10){
    const k=(y*c.width+x)*4
    if(d[k+3]>80&&Math.min(d[k],d[k+1],d[k+2])<207){
      hash=(hash*13+d[k]+d[k+1]*257+d[k+2]*391+k)%1000000007
      count++
      bin[Math.min(5,Math.floor(x*6/c.width))]++
    }
  }
  return {count,hash,bin}
 })
 const snap=(w,name)=>p.screenshot({path:'shots/'+w+'-'+name+'.png',fullPage:true})
 const dimensions=()=>p.evaluate(()=>{
  const too=[]
  if(document.documentElement.scrollWidth>innerWidth+1)too.push('page: '+(document.documentElement.scrollWidth-innerWidth))
  for(const el of document.querySelectorAll('.top,#home,#sections,figure,#controls,.row,.group,.metrics,#copy,#formula,.more,aside,.act,#note,#workspace,#keys,footer,#transport,.options,.seq, #underplot, .katex-display')){
    if(el.clientWidth&&el.scrollWidth-el.clientWidth>2)too.push([el.id||el.className,el.scrollWidth-el.clientWidth])
  }
  return too
 })
 const painted=()=>p.evaluate(()=>window.painted)
 const watch=()=>click('[data-mode=watch]'),explore=()=>click('[data-mode=explore]')
 for(const w of (widths.length?widths:[1440,1280,1040,946,800,540,390,360,320])){
  await p.setViewportSize({width:w,height:w===1440?900:w<945?844:760})
  await click('#home')
  await p.mouse.move(1,1)
  const start=await signature()
  assert.ok(start.count>300&&start.bin.every(k=>k>0),'missing device '+JSON.stringify(start))
  if(w===1440||w===390){
    await snap(w,'start')
    await click('#play')
    await p.waitForFunction(()=>+document.querySelector('#scrub').value>.73)
    await click('#play')
    const moved=await signature()
    assert.notEqual(moved.hash,start.hash)
    await snap(w,'moving')
    await click('#reset')
    await click('#next')
    assert.equal(await p.locator('#headline').innerText(),film[1].title)
    await click('#prev')
    assert.equal(await p.locator('#headline').innerText(),film[0].title)
    for(const k of ['protocol','notation','about']){
     await click('[data-open='+k+']')
     assert.ok(await p.locator('dialog').isVisible())
     await p.keyboard.press('Escape')
    }
  }
  const focus=w===1440||w===390
  const selected=film
  for(const f of selected){
   await cue(f.i)
   assert.equal(await p.locator('#headline').textContent(),f.title)
   if(focus){
    const sig=await signature()
    assert.ok(sig.count>45,'blank '+f.i+' at width '+w)
    const expected={4:'74.21%',5:'93.30%',6:'100%',7:'100%',8:'50%',9:'100%'}[f.i]
    if(expected)assert.deepEqual((await painted()).slice(-4),['Signs alone','50%','With the qubit',expected])
    if([5,6,8,11,15,20].includes(f.i))await snap(w,'story'+f.i)
    await p.locator('#derive').evaluate(el=>el.click())
    assert.ok((await p.locator('#drawer-text').textContent()).length>60)
    await p.locator('#close').evaluate(el=>el.click())
   }
   const watchIssues=await dimensions()
   if(watchIssues.length)overflow.push([w,f.i,'watch',watchIssues])
   await p.locator('#jump').evaluate(el=>el.click())
   assert.ok(await p.locator('body').evaluate(el=>el.classList.contains('lab')))
   const labIssues=await dimensions()
   if(labIssues.length)overflow.push([w,f.i,'explore',labIssues])
   await p.locator('#jump').evaluate(el=>el.click())
   assert.equal(await p.locator('#headline').textContent(),f.title)
  }
  if(focus){
   await cue(7)
   await click('[data-phase="8"]')
   assert.equal((await painted()).at(-1),'50%')
   await click('[data-phase="7"]')
   assert.equal((await painted()).at(-1),'100%')
   await explore()
   await key('dephase')
   assert.equal((await painted()).at(-1),'50%')
   await key('letter','B')
   assert.equal((await painted()).at(-1),'100%')
   await key('example')
   await key('states','sphere')
   assert.ok((await painted()).includes('50.00%'))
   await watch()
   await cue(film.length-1)
   await click('[data-bonus]')
   await click('#play')
   for(const b of epilogue){
    await val('#scrub',b.start)
    assert.equal(await p.locator('#headline').textContent(),b.title)
    await explore()
    assert.ok((await p.locator('#controls').innerText()).length>15)
    await watch()
    const issues=await dimensions()
    if(issues.length)overflow.push([w,'epilogue',b.i,issues])
   }
   await click('[data-main]')
   assert.equal(await p.locator('#headline').textContent(),film.at(-1).title)
  }
  await cue(0);await explore()
  await val('[data-range=n]',10)
  assert.equal(await p.locator('.seq button').count(),10)
  await key('index',9)
  await key('letter','B')
  await key('sign','-')
  await click('[data-section="1"]')
  await key('states','sphere')
  assert.match(await p.locator('#headline').textContent(),/B$/)
  const more=await dimensions()
  if(more.length)overflow.push([w,'extra','sphere',more])
  if(focus){
   const c=await p.locator('#scene').boundingBox()
   const first=await signature()
   await p.mouse.move(c.x+c.width*.3,c.y+c.height*.37)
   await p.mouse.down();await p.mouse.move(c.x+c.width*.5,c.y+c.height*.65,{steps:4});await p.mouse.up()
   assert.notEqual(first.hash,(await signature()).hash)
   await click('#recenter')
   await click('#expand');assert.ok(await p.locator('body.focus').count())
   await p.keyboard.press('Escape')
   await val('[data-range=n]',2)
   await key('draw')
   await p.waitForFunction(()=>document.querySelector('#caption').textContent.startsWith('Sampled run'),null,{timeout:6000})
   await click('[data-section="2"]');await key('history','tree');await key('allA')
   await key('history','area');await val('[data-range=n]',4);await key('stage',2)
   assert.ok((await painted()).includes('1 / 65,535'))
   await key('history','fold');await key('merge');await key('merge');await key('history','square');await val('[data-range=n]',6)
   await click('[data-section="3"]');await click('[data-section="2"]')
   assert.equal(await p.locator('[data-key=history][aria-pressed=true]').innerText(),'Zoom')
   await click('[data-section="3"]')
   await key('metric','chart');await key('read')
   for(const v of [2,0,1])await key('scale',v)
   await key('metric','compare');await key('inspect');await key('axis','Z')
   await val('[data-range=after]',4)
   await snap(w,'intervention')
   await key('metric','goal');await val('[data-range=goal]',300)
   await key('metric','halves');await val('[data-range=n]',9)
   await snap(w,'bits')
   await click('[data-section="4"]')
   await key('signView','loss');await key('hiddenSign')
   assert.match(await p.locator('#controls').innerText(),/50%/)
   await key('signView','frontier')
   await val('[data-range=backup]',0)
   assert.match(await p.locator('#controls').innerText(),/2.60032%/)
   await val('[data-range=backup]',60)
   await snap(w,'frontier')
   await key('signView','bench')
   await snap(w,'bench')
   await val('[data-range=cut]',997)
   await key('cut',880)
   await click('#derive')
   assert.equal(await p.locator('#drawer-title').textContent(),'A two-call prediction')
   await click('#close')
  }
  await watch()
  console.log(w+'px views checked · device sample '+start.count+' pixels')
 }
 assert.ok(await p.evaluate(()=>Array.from(document.querySelectorAll('[data-pdf]')).every(el=>el.href.startsWith('blob:'))))
 const num=await p.evaluate(async()=> (await (await fetch(document.querySelector('.paper').href)).blob()).size)
 assert.equal(num,readFileSync('../paper/Quantum_Discrimination_and_Memory.pdf').length)
 assert.equal(issue.length,0,JSON.stringify(issue.slice(0,4)))
 assert.equal(overflow.length,0,JSON.stringify(overflow.slice(0,8)))
 console.log('Offline, no JS issues, all layout and integration checks passed.')
}finally{await browser.close()}
