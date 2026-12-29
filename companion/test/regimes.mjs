import assert from 'node:assert/strict'
import {createRequire} from 'node:module'
import {mkdirSync} from 'node:fs'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
const url=process.env.PAGE_URL||new URL('../dist/Quantum_Feedback.html',import.meta.url).href
const widths=process.argv.length>2?process.argv.slice(2).map(Number):[1440,1024,768,390,320]
mkdirSync('shots',{recursive:true})
try{
 for(const width of widths){
  const errors=[]
  const page=await browser.newPage({viewport:{width,height:width>=1200?900:844},deviceScaleFactor:1,reducedMotion:'reduce',offline:!process.env.PAGE_URL})
  page.setDefaultTimeout(3500)
  page.on('pageerror',e=>{errors.push(e.message);console.error(e.message)})
  await page.goto(url+'#regimes')
  await page.evaluate(()=>document.fonts.ready)
  const $=s=>page.locator(s)
  const choose=i=>$('[data-page="'+i+'"]').click()
  const plot=$('#theory-scene')
  const label=()=>plot.getAttribute('aria-label')
  const range=(selector,n)=>$(selector).evaluate((e,v)=>{e.value=v;e.dispatchEvent(new Event('input',{bubbles:true}))},n)
  async function shot(name){
    await page.screenshot({path:'shots/theory-'+width+'-'+name+'.png',fullPage:true})
    const result=await page.evaluate(()=>{
      const canvas=document.getElementById('theory-scene')
      const bytes=canvas.getContext('2d').getImageData(0,0,canvas.width,canvas.height).data
      let n=0
      for(let k=3;k<bytes.length;k+=16)if(bytes[k]>64)n++
      const home=document.getElementById('home').getBoundingClientRect()
      const nav=document.getElementById('modes').getBoundingClientRect()
      const right=document.querySelector('.refs').getBoundingClientRect()
      const overlaps=nav.top<home.bottom&&nav.bottom>home.top&&(nav.x<home.right||nav.right>right.x)
      return {n,overlaps,overflow:document.documentElement.scrollWidth-innerWidth}
    })
    assert.ok(result.n>320,JSON.stringify(result))
    assert.equal(result.overlaps,false,'header overlap at '+width)
    assert.ok(result.overflow<=1,'overflow at '+width)
    assert.deepEqual(errors,[])
  }
  await shot('curve')
  assert.match(await label(),/6.25%.*0.3906%.*0$/)
  await $('#theory-details').click()
  assert.equal(await $('#drawer-title').textContent(),'Three illustrative rates')
  assert.equal(await $('#drawer-text .katex-display').count(),3)
  await $('#close').click()
  await range('#theory-h',8)
  await range('#theory-value',8)
  assert.match(await label(),/2\^−2,396,746/)
  await shot('deep')
  await range('#theory-h',2)
  await choose(1)
  assert.match(await label(),/332 calls.*9 calls.*3 calls/)
  await shot('calls')
  await range('#theory-value',300)
  assert.match(await label(),/996 calls.*10 calls.*3 calls/)
  await range('#theory-value',1)
  assert.match(await label(),/3 calls.*2 calls.*2 calls/)
  await choose(2)
  await shot('rule')
  assert.equal(await label(),'Doubly exponential decay')
  await $('#infinite').click()
  assert.equal(await label(),'Finite certainty')
  assert.ok(await $('#theory-h').isDisabled())
  await $('#in-span').click()
  assert.equal(await label(),'Exponential decay')
  await shot('override')
  await $('#spin-pair').click()
  assert.equal(await label(),'Doubly exponential decay')
  await range('#theory-h',1)
  assert.equal(await label(),'Exponential decay')
  await $('#theory-details').click()
  assert.equal(await $('#drawer-title').textContent(),'Theorem 1 and height')
  assert.ok(await $('#drawer-text .katex-display').count()>=2)
  await $('#close').click()
  await $('#theory-return').click()
  assert.ok(await $('#workspace').isVisible())
  await range('#scrub',107)
  await $('[data-mode="theory"]').click()
  await page.keyboard.press('Escape')
  assert.equal(await $('#scrub').inputValue(),'107')
  await $('[data-mode="explore"]').click()
  const name=await $('#headline').textContent()
  await $('[data-mode="theory"]').click()
  await $('#theory-return').click()
  assert.equal(await $('#headline').textContent(),name)
  assert.equal(await $('[data-mode="explore"]').getAttribute('aria-pressed'),'true')
  assert.deepEqual(errors,[])
  if(width===widths[0]||width===widths.at(-1)){
   await page.emulateMedia({reducedMotion:'no-preference'})
   await $('[data-mode="theory"]').click()
   await choose(0)
   const hash=()=>plot.evaluate(el=>{
    const ctx=el.getContext('2d'),d=ctx.getImageData(0,0,el.width,el.height).data
    let state=0
    for(let k=3;k<d.length;k+=64)state=(state*19+d[k])%1000000007
    return state
   })
   const frames=new Set()
   for(let i=0;i<7;i++){
    await page.waitForTimeout(170)
    frames.add(await hash())
   }
   assert.ok(frames.size>=3,'Animated plot did not change')
   const box=await plot.boundingBox()
   const f=Math.min(box.width/(box.width<536?670:1000),box.height/(box.width<536?530:535))
   const left=(box.width-(box.width<536?670:1000)*f)/2
   await page.mouse.move(box.x+left+f*(box.width<536?103:119),box.y+box.height/2)
   await page.mouse.down()
   assert.equal(await $('#theory-value').inputValue(),'0')
   await page.mouse.move(box.x+box.width-left-33*f,box.y+box.height/2,{steps:7})
   await page.mouse.up()
   assert.equal(await $('#theory-value').inputValue(),'8')
   await $('#theory-replay').click()
   await $('[data-mode="watch"]').click()
   await $('#play').click()
   await page.waitForTimeout(200)
   await $('[data-mode="theory"]').click()
   const time=await $('#scrub').inputValue()
   await page.waitForTimeout(200)
   await $('#theory-return').click()
   assert.equal(await $('#scrub').inputValue(),time)
   assert.equal(await $('#play').getAttribute('aria-label'),'Play')
   assert.deepEqual(errors,[])
   console.log(width+'px animation, pointer selection and playback pause passed')
  }
  console.log('Theory charts, navigation, targets and theorem verified at',width)
  await page.close()
 }
}finally{await browser.close()}
