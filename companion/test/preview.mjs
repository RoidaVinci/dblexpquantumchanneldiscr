import {createRequire} from 'node:module'
import {mkdirSync} from 'node:fs'
import {film} from '../src/story.js'
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--disable-dev-shm-usage']})
const [w=1350,h=824,...views]=process.argv.slice(2)
mkdirSync('shots',{recursive:true})
try{
 const p=await browser.newPage({viewport:{width:+w,height:+h},deviceScaleFactor:1,offline:true})
 p.on('pageerror',e=>console.log('JS issue',e.message))
 p.on('console',m=>{if(m.type()==='error')console.log(m.text().slice(0,100))})
 await p.goto(new URL('../dist/Quantum_Feedback.html',import.meta.url).href)
 p.setDefaultTimeout(2500)
 await p.evaluate(async()=>{await document.fonts.ready})
 for(const v of views.length?views:['0']){
  const [idx,...mods]=v.split('-')
  await p.evaluate(t=>{
   document.querySelector('[data-mode="watch"]').click()
   const el=document.querySelector('#scrub')
   el.value=t
   el.dispatchEvent(new Event('input',{bubbles:true}))
  },film[+idx].start)
  for(const m of mods){
   if(m==='lab')await p.click('#jump')
   else if(m==='derive')await p.click('#derive')
   else if(m==='focus')await p.click('#expand')
   else if(m.includes('=')){
    const [x,y]=m.split('=')
    await p.locator('[data-range="'+x+'"]').evaluate((e,v)=>{e.value=v;e.dispatchEvent(new Event('input',{bubbles:true}))},y)
   }else if(m)await p.locator('[data-key="'+m+'"]').first().click()
  }
  await p.mouse.move(1,1)
  await p.evaluate(()=>window.scrollTo(0,0))
  await p.screenshot({path:'shots/'+w+'-'+v+'.png',fullPage:true})
  if(await p.evaluate(()=>document.querySelector('dialog').open))await p.keyboard.press('Escape')
  if(await p.evaluate(()=>document.body.classList.contains('focus')))await p.click('#expand')
 }
}finally{await browser.close()}
