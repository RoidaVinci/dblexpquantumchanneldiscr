import {build} from 'esbuild'
import {createRequire} from 'node:module'
import {mkdirSync,writeFileSync} from 'node:fs'
mkdirSync('shots',{recursive:true})
const {chromium}=createRequire(import.meta.url)(process.env.PW_ROOT||'playwright')
const bundle=await build({entryPoints:['graphics/instrument.js'],bundle:true,format:'iife',write:false})
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH,args:['--enable-unsafe-swiftshader','--disable-dev-shm-usage']})
try{
 const page=await browser.newPage()
 page.on('pageerror',e=>console.error(e))
 await page.addScriptTag({content:bundle.outputFiles[0].text})
 const [picture,anchors]=await page.evaluate(()=>window.renderNow())
 writeFileSync('graphics/instrument.png',Buffer.from(picture.split(',')[1],'base64'))
 writeFileSync('graphics/anchors.json',JSON.stringify(anchors,null,2))
 await page.evaluate(async image=>{
 document.body.style='margin:0;background:#fdfdfb'
 const img=new Image();img.src=image;img.width=850;document.body.appendChild(img);await img.decode()
 },picture)
 await page.screenshot({path:'shots/device.png',clip:{x:0,y:0,width:850,height:480}})
}finally{await browser.close()}
