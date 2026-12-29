import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {memoryTrace,reducedHistory,factor,bench,tails,coin,MAX_N,R,Z,denom,error,floor,bias,counts,branch,optimal,trial,twoCall,readReset,interrupt,setting,initial} from '../src/model.js'
import {film,at,length} from '../src/story.js'
import {memoryPose} from '../src/states.js'
import {Vector3} from 'three'
import {bitCount,errors,calls,numberAt,classification,ORDINARY,DOUBLE,PERFECT} from '../src/regime-model.js'

function check(x,y,msg='probability',tol=1e-12){
 assert.ok(Number.isFinite(x)&&Number.isFinite(y)&&Math.abs(x-y)<=Math.max(1e-323,tol*Math.max(Math.abs(x),Math.abs(y))),msg+' '+x+' vs '+y)
}
const sq=x=>x*x
// Propagate four printed pairs before conditioning on the first sign.
// These are the raw detector rows in (c,b,a), acting on the encoded qubit.
function exactRows([u,v],angle,settingSign=1){
 const [c,s]=angle,out=[]
 for(const j of [-1,1]){
  let a=[u*c/2,j*v*R],b=[u*c/2,j*settingSign*u*s*R]
  out.push([a[0],j*a[1]],[j*b[1],b[0]])
 }
 return out
}
function reference(n,cut=0,axis='X'){
 // Iterate the mixed state by a low-rank ensemble. No division by rare weights.
 let paths=[[1,0]]
 for(let i=1;i<=n;i++){
  const a=setting(n-i)
  paths=paths.flatMap(v=>{
   // The two signs have the same corrected output, so combine their weights.
   const [A,B]=exactRows(v,a)
   return [A.map(x=>x/R),B.map(x=>x/R)]
  })
  if(i===cut)paths=paths.flatMap(([u,v])=>axis==='Z'?[[u,0],[0,v]]:[[(u+v)/2,(u+v)/2],[(u-v)/2,(v-u)/2]])
 }
 check(paths.reduce((p,[u,v])=>p+sq(u)+sq(v),0),1,'conservation')
 return paths.reduce((p,[u,v])=>p+sq(u-v)/2,0)
}
check(optimal.e,.02600322982590765)
check(twoCall(optimal.first,optimal.A,optimal.B),optimal.e)
check(readReset(1),(1-R)/2)
assert.deepEqual(counts(100),{q:9,limited:105})
assert.ok(floor(6)/error(6)>1.7e13)
for(let e=1;e<=300;e++){
 const {q,limited}=counts(e)
 assert.ok(error(q)<=10**(-e)&&error(q-1)>10**(-e))
 assert.ok(floor(limited)<=10**(-e)&&floor(limited-1)>10**(-e))
}
check(tails(bench[0].density,880)[0],.9976071400876215)
check(tails(bench[1].density,880)[0],.000015915981504969347)
assert.equal(coin(2**-1024,()=>0),true)
assert.equal(coin(2**-1024,()=>.1),false)
// Appendix B.1 in computational coordinates. Trace out the other spin
// and the reference independently, without using the detector update.
function checkProbe({u,v},[cos,sin]){
 for(const sigma of [1,-1]){
  const c=[R,0,0,R],b=[.5,-.5,-.5,-.5],a=[.5,.5,.5,-.5]
  const psi=c.flatMap((z,i)=>[u*cos*z,u*sin*b[i]+sigma*v*a[i]])
  for(const bit of [4,2]){
   let p0=0,p1=0,off=0
   for(let i=0;i<8;i++)if(!(i&bit)){
    p0+=sq(psi[i])
    p1+=sq(psi[i|bit])
    off+=psi[i]*psi[i|bit]
   }
   check(p0,.5,'spin population 0')
   check(p1,.5,'spin population 1')
   assert.ok(Math.abs(off)<1e-14)
  }
 }
}
function checkState(state){
 for(const visibility of [0,1]){
  const pose=memoryPose({state,visibility})
  const {u,v}=state
  for(const {point,sign} of pose.tips){
   const expected=pose.project(new Vector3(sign*visibility*2*u*v,u*u-v*v,0))
   assert.ok(point.every((z,i)=>Math.abs(z-expected[i])<1e-13))
  }
  if(!visibility)assert.equal(pose.tips.length,1)
 }
}
checkProbe(initial,optimal.first)
for(const row of branch(2,'A',[optimal.first,optimal.A]))checkProbe(row.pre,[row.c,row.s])
for(const row of branch(2,'B',[optimal.first,optimal.B]))checkProbe(row.pre,[row.c,row.s])
let histories=0,cuts=0
for(let n=1;n<=MAX_N;n++){
 const z=Z(n-1)
 const f=factor(n)
 check(f.total,Z(n),'product area')
 assert.equal(f.oldDen*f.firstDen,denom(n))
 const waiting=new Float64Array(n),dephased=new Float64Array(n)
 check(Z(n),z*z/(1+2*z),'squaring')
 assert.equal(denom(n)+1n,(denom(n-1)+1n)**2n)
 let sum=0
 for(let i=0;i<2**n;i++){
   const letters=i.toString(2).padStart(n,'0').replaceAll('0','A').replaceAll('1','B')
   const rows=branch(n,letters),row=rows.at(-1)
   for(const {pair} of rows)check(pair.A.p+pair.B.p,1)
   for(const step of rows)checkProbe(step.pre,[step.c,step.s])
   checkState(row.next)
   check(bias(row.next),i===0?0:1)
   if(i===0)check(row.p/2,error(n),'all agreements')
   for(const {i,next,p} of rows) {
     const reduced=reducedHistory(n,i+1)
     if(letters.slice(0,i+1).includes('B')){
       check(next.u,reduced.state.u,'two-track u')
       check(next.v,reduced.state.v,'two-track v')
     }else waiting[i]+=row.p
   }
   for(let cut=1;cut<n;cut++){
     const accuracy=memoryTrace(n,letters,cut).at(-1).accuracy
     if(letters.slice(cut).includes('B'))check(accuracy,1)
     else {assert.equal(accuracy,.5);dephased[cut-1]+=row.p*.5}
   }
   sum+=row.p
   histories++
 }
 check(sum,1)
 for(let j=1;j<=n;j++)check(waiting[j-1],reducedHistory(n,j).pWaiting)
 for(let j=1;j<n;j++)check(dephased[j-1],interrupt(n,j,'Z'),'dephasing')
 // Direct amplitude subtraction is only a reliable oracle down to ~1e-30.
 if(n<7)check(reference(n),error(n),'direct experiment',1e-10)
 for(let k=1;k<n;k++)for(let a of ['Z','X']){
   const direct=reference(n,k,a),analytic=interrupt(n,k,a)
   assert.ok(Math.abs(direct-analytic)<1e-29+1e-12*analytic)
   assert.ok(analytic>=error(n))
   cuts++
 }
 assert.ok(readReset(n)>=floor(n))
}
check(memoryTrace(3,'BAA').at(-1).p,2/17)
check(memoryTrace(3,'BAA',1).at(-1).accuracy,.5)
check(memoryTrace(3,'BAA').at(-1).accuracy,1)
for(const [s,g] of [[.1,1],[.9,-1]]){
 const t=trial(4,()=>s===.1?.15:.9)
 assert.equal(t.sigma,g)
 if(t.letters.includes('B'))assert.equal(t.guess,g)
}
const data=readFileSync('src/frontier.csv','utf8').trim().split('\n').slice(1).map(l=>l.split(',').map(Number))
assert.ok(data.every(([u,e],i)=>!i||(data[i-1][0]<u&&data[i-1][1]<e)))
assert.ok(Math.abs(data.find(([u])=>u===80)[1]-3.44845)<1e-5)
for(const f of film){assert.equal(at(f.start),f);assert.ok(f.end-f.start>0)}
assert.equal(at(length),film.at(-1))
console.log(histories+' histories with spin marginals and memory projections, '+cuts+' measurement interventions, 300 budgets, two-call optimum, '+data.length+' frontier points and '+film.length+' scenes passed.')

// Check inverse targets against exact rational inequalities, including the
// two neighboring integer budgets at each transition.
for(const height of [1,2,3,4,5,6,7,8,Infinity]){
 assert.equal(classification(height,true),ORDINARY)
 assert.equal(classification(height,false),height===Infinity?PERFECT:height===1?ORDINARY:DOUBLE)
}
for(let h=2;h<=8;h++){
 assert.deepEqual(errors(0,h),[.5,.5,.5])
 assert.deepEqual(errors(1,h),[.25,.25,.25])
 for(let n=0;n<=8;n++){
   assert.equal(bitCount(n,h),1+(h**n-1)/(h-1))
   assert.notEqual(numberAt(n,h,DOUBLE),'0')
   assert.equal(numberAt(n,h,PERFECT)==='0',n>=3)
 }
 for(let digits=1;digits<=300;digits++){
  const target=10n**BigInt(digits)
  const [ordinary,double,perfect]=calls(digits,h)
  const denom=(n,base)=>2n**BigInt(base===1?1+n:1+(base**n-1)/(base-1))
  for(const [n,base] of [[ordinary,1],[double,h]]){
    assert.ok(denom(n-1,base)<target)
    assert.ok(denom(n,base)>=target)
  }
  assert.equal(perfect,digits===1?2:3)
 }
}
assert.deepEqual(calls(100,2),[332,9,3])
assert.equal(numberAt(8,8,DOUBLE),'2^−2,396,746')
console.log('All three regimes and 2,100 height and target combinations passed.')
