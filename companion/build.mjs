import {build} from "esbuild"
import {readFileSync,writeFileSync, mkdirSync} from "node:fs"
import {join} from "node:path"

const read=p=>readFileSync(p,"utf8")
const b64=p=>readFileSync(p).toString('base64')
const fonts={
 'Inter':['@fontsource-variable/inter','inter-latin-wght-normal','100 900'],
 'Source Serif':['@fontsource-variable/source-serif-4','source-serif-4-latin-wght-normal','200 900'],
 'Plex Mono':['@fontsource/ibm-plex-mono','ibm-plex-mono-latin-400-normal','400']
}
const styles=Object.entries(fonts).map(([name,[folder,font,w]])=>
  `@font-face{font-family:"${name}";font-weight:${w};font-style:normal;font-display:swap;src:url(data:font/woff2;base64,${b64("node_modules/"+folder+"/files/"+font+".woff2")}) format("woff2")}`).join('\n')
const math=read('node_modules/katex/dist/katex.min.css')
  .replace(/src:url\(fonts\/(.*?\.woff2)\).*?\}/g,(_,font)=>'src:url(data:font/woff2;base64,'+b64('node_modules/katex/dist/fonts/'+font)+') format("woff2")}')
if (math.includes('url(fonts/')) throw Error('Math font missing')
const modules=['three','katex','lucide',...Object.values(fonts).map(f=>f[0])]
const notices=modules.map(folder=>folder+"\n"+read('node_modules/'+folder+'/LICENSE')).join('\n\n')
const {outputFiles}=await build({entryPoints:['src/app.js'],bundle:true,minify:true,write:false,legalComments:'inline',loader:{'.csv':'text','.png':'dataurl'},target:'es2020',format:"iife"})
const script=outputFiles[0].text.replace(/<\/script/ig,'<\\/script')
const html=read('src/page.html')
 .replace('/*STYLE*/',()=>[styles,math,read('src/style.css'),read('src/mobile.css'),read('src/theory.css')].join('\n'))
 .replace('/*SCRIPT*/',()=>script)
 .replace('/*PDF*/',()=>b64('../paper/Quantum_Discrimination_and_Memory.pdf'))
 .replace('/*NOTICES*/',()=>notices.replaceAll('<','&lt;'))
mkdirSync('dist',{recursive:true})
writeFileSync('dist/Quantum_Feedback.html',html)
writeFileSync('NOTICE.txt',notices)
console.log('Standalone HTML '+Math.ceil(Buffer.byteLength(html)/1024)+' KiB')
