import {createRequire} from 'node:module'
import {mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
import {epilogue,film} from '../src/story.js'
import {optimal} from '../src/model.js'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
const root=process.env.PAGE_URL||new URL('../dist/Quantum_Feedback.html',import.meta.url).href
const widths=process.argv.slice(2).map(Number)
mkdirSync('shots',{recursive:true})
try{
 for(const width of widths.length?widths:[1360,768,390,320]){
  const errors=[]
  const p=await browser.newPage({viewport:{width,height:width>1000?840:850},offline:!process.env.PAGE_URL})
  p.setDefaultTimeout(3000)
  p.on('pageerror',e=>errors.push(e.message))
  await p.addInitScript(()=>{
   const api=CanvasRenderingContext2D.prototype,write=api.fillText,clear=api.clearRect
   window.drawn=[]
   api.clearRect=function(...a){if(this.canvas.id==='scene')window.drawn=[];return clear.apply(this,a)}
   api.fillText=function(...a){if(this.canvas.id==='scene')window.drawn.push(String(a[0]));return write.apply(this,a)}
  })
  const el=s=>p.locator(s).first()
  const click=s=>el(s).click()
  const seek=t=>el('#scrub').evaluate((slider,value)=>{
   slider.value=value
   slider.dispatchEvent(new Event('input',{bubbles:true}))
  },t)
  async function frame(t,name){
   if(t!==null)await seek(t)
   const result=await p.evaluate(()=>{
     const cv=document.getElementById('scene'),ctx=cv.getContext('2d')
     const pixels=ctx.getImageData(0,0,cv.width,cv.height).data
     let count=0,hash=0
     for(let j=0;j<pixels.length;j+=52){
      if(pixels[j+3]>100&&pixels[j]<200)count++
      hash=(hash*13+pixels[j+1]+pixels[j+3]*7)%1000000007
     }
     const overflow=[...document.querySelectorAll('.top,#sections,figure,#controls,#copy,#formula,#underplot,aside,.more,#transport,.options,button')].some(x=>x.clientWidth>0&&x.scrollWidth>x.clientWidth+2)
     return {count,hash,text:window.drawn,overflow:overflow||document.documentElement.scrollWidth>innerWidth+1}
   })
   assert.ok(result.count>200,'Blank frame at '+width+'px, t='+t)
   assert.equal(result.overflow,false,'Overflow at '+width+'px, t='+t)
   if(name)await p.screenshot({path:'shots/sign-'+width+'-'+name+'.png',fullPage:true})
   return result
  }
  await p.goto(root+'#missing-sign')
  await p.evaluate(()=>document.fonts.ready)
  assert.equal(await el('#play').getAttribute('aria-label'),'Pause')
  await click('#play')
  assert.equal(+await el('#scrub').getAttribute('max'),epilogue.at(-1).end)
  const report=await frame(4,'report')
  assert.ok(report.text.includes('Opposite')&&report.text.at(-1)==='+')
  assert.equal((await frame(8)).text.at(-1),'−')
  const paired=await frame(18,'pair')
  const pct=((1-optimal.e)*100).toFixed(2)+'%'
  assert.ok(paired.text.includes(pct))
  assert.equal(paired.text.filter(s=>s==='50%').length,8)
  const hashes=new Set()
  for(const t of [26,27,28,29,30,30.5,31,32,33])hashes.add((await frame(t)).hash)
  assert.ok(hashes.size>=7)
  const hidden=await frame(35,'hidden')
  assert.equal(hidden.text.at(-1),'50%')
  assert.equal(hidden.text.filter(s=>s==='Withheld').length,2)
  for(const [mode,isLost] of [['full',false],['letter',true]]){
   const b='[data-report="'+mode+'"]'
   await click(b)
   assert.equal(await el(b).getAttribute('aria-pressed'),'true')
   assert.equal((await frame(null)).text.at(-1),isLost?'50%':pct)
   const before=await el('#scrub').inputValue()
   await click('#jump')
   assert.equal(await el('[data-key="hiddenSign"]').getAttribute('aria-checked'),String(isLost))
   await click('#jump')
   assert.equal(await el('#scrub').inputValue(),before)
   assert.equal(await el(b).getAttribute('aria-pressed'),'true')
  }
  const start=await frame(39.5)
  assert.ok(start.text.includes('2.60032%'))
  const end=await frame(49,'backup')
  assert.ok(end.text.includes('80%')&&end.text.includes('3.44845%')&&end.text.includes('+33%'))
  await click('#derive')
  assert.equal(await el('#drawer-title').innerText(),'The price of a backup')
  await click('#close')
  await click('#underplot [data-main]')
  assert.equal(await el('#headline').textContent(),film[0].title)
  assert.ok(!p.url().endsWith('#missing-sign'))
  await seek(277)
  await click('[data-bonus]')
  await click('#play')
  await seek(34)
  await click('[data-mode="theory"]')
  await click('#theory-return')
  assert.equal(await el('#scrub').inputValue(),'34')
  await click('[data-main]')
  assert.equal(await el('#scrub').inputValue(),'277')
  await p.emulateMedia({reducedMotion:'reduce'})
  await click('[data-bonus]')
  await click('#play')
  assert.equal((await frame(28)).text.at(-1),pct)
  assert.equal((await frame(34)).text.at(-1),'50%')
  assert.deepEqual(errors,[])
  console.log(width+'px · '+hashes.size+' distinct loss frames, both reports, backup costs, navigation and reduced motion passed')
  await p.close()
 }
}finally{await browser.close()}
