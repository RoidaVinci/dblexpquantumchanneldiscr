// Equal priors. Storing amplitudes avoids loss of precision in arccos near 1.
export const MAX_N=10, R=Math.SQRT1_2, PI=Math.PI
export const clamp=(a,x,b)=>Math.min(b,Math.max(a,x))
export const Z=n=>{const u=2**(-(2**n));return u/(1-u)}
export const denom=n=>(1n<<BigInt(2**n))-1n
export const error=n=>Z(n)/2
export const floor=n=>.25*(1/9)**n
export const bounds=n=>({guesses:Z(n),ideal:error(n),classical:floor(n),parallel:floor(n),abstain:3**(-n)})
export function counts(e){
 let q=1
 while(Math.log10(error(q))>-e && q<MAX_N)q++
 return {q,limited:Math.ceil((e-Math.log10(4))/Math.log10(9))}
}
export function setting(remaining) {
 const z=Z(remaining),d=1+2*z
 return [Math.sqrt(2*z/d),Math.sqrt(1/d)]
}
export const initial={u:1,v:0}
export function bloch({u,v},sigma=1){return [sigma*2*u*v,0,u*u-v*v]}
export function bias({u,v}){return 2*u*v}
export const errOf=({u,v})=>(u-v)**2/2
export const overlap=({u,v})=>Math.abs(u*u-v*v)

// The corrected qubit is u|0> + sigma v|1>. Each sign j has half
// the probability of the corresponding letter. The norm gives the latter.
export function outcomes({u,v},[c,s]) {
 const normalized=(x,y)=>{
   const r=Math.hypot(x,y)
   return {u:r?x/r:1,v:r?y/r:0,p:r*r}
 }
 return {A:normalized(u*c*R,v),B:normalized(u*s,u*c*R)}
}
export function branch(n,letters,override=null){
 let state=initial, p=1, logp=0, rows=[]
 for(let i=0;i<n;i++){
   const [c,s]=override?.[i]??setting(n-i-1)
   const pair=outcomes(state,[c,s]), letter=letters[i]??'A'
   const next=pair[letter]
   p*=next.p
   logp+=Math.log10(next.p)
   rows.push({i,c,s,pre:state,pair,letter,next,p,logp})
   state=next
 }
 return rows
}
// Backward induction for the exact finite two-call optimum (B.3).
export function optimum2(){
 const K=x=>x/(1-x), A=x=>2*x+K(x)
 const q1=1-R, q2=s=>2*s+K(A(s))
 let l=0,r=.09
 for(let i=0;i<64;i++){const x=(l+r)/2;if(q2(x)<q1)l=x;else r=x}
 const s=(l+r)/2, t=.5
 const w1=(.5*(1-A(s))**2)/(1+t/(1-s)**2)
 function coeff(w){return [Math.sqrt(w/(w+t)),Math.sqrt(t/(w+t))]}
 return {e:s/2,first:coeff(w1),A:[R,R],B:coeff((1-s)**2)}
}
export const optimal=optimum2()
export function twoCall(first,afterA,afterB) {
 const pair=outcomes(initial,first)
 let error=0
 for(const [letter,probe] of [['A',afterA],['B',afterB]]){
  const second=outcomes(pair[letter],probe)
  for(const v of Object.values(second))error+=pair[letter].p*v.p*errOf(v)
 }
 return error
}
export const degrees=theta=>[Math.cos(theta*PI/180),Math.sin(theta*PI/180)]
export function conditional(n,letters,i,angle=null){
 const path=branch(n,letters,angle===null?null:{[i]:degrees(angle)})
 return path[i]
}
// Split probabilities below the resolution of a single uniform draw.
export function coin(p,random=Math.random) {
 const block=2**-26
 if(p<=0)return false
 while(p<block){
  if(random()>=block)return false
  p/=block
 }
 return random()<p
}
export function trial(n,random=Math.random) {
 let state=initial,letters='',signs=''
 const sigma=random()<.5?1:-1
 for(let i=0;i<n;i++){
  const pair=outcomes(state,setting(n-i-1))
  const l=coin(pair.A.p,random)?'A':'B'
  letters+=l
  signs+=random()<.5?'+':'-'
  state=pair[l]
 }
 const guess=letters.includes('B')?sigma:(random()<.5?1:-1)
 return {n,letters,signs,sigma,guess}
}
// Repeated one-call test with an X measurement and a classical record.
export function readReset(n) {
 const {A,B}=outcomes(initial,[R,R])
 const yes=B.p*(1+bias(B))/2, no=B.p*errOf(B)
 let p=new Map([[0,1]])
 for(let i=0;i<n;i++){
  const t=new Map()
  for(const [d,m] of p)for(const [step,w] of [[0,A.p],[1,yes],[-1,no]])
   t.set(d+step,(t.get(d+step)??0)+m*w)
  p=t
 }
 let e=0
 for(const [d,m] of p)if(d<=0)e+=m*(d===0?.5:1)
 return e
}
// After B the amplitude ratio is +/-sqrt(z). A run of A outcomes applies
// diag(sqrt(z),1). A further B restores perfect readout.
export function interrupt(n,after,axis='X') {
 if(after<1||after>=n)return error(n)
 const z=Z(n-after),all=Z(n)
 // Z dephasing kills the off-diagonal. X dephasing equalizes the populations.
 if(axis==='Z')return all/2+(z-all)/(1+z)
 return ((1-z)**2/4+all)/(1+z)
}

// B.6. Normalize at the mode to avoid underflow in the binomial tails.
export const TRIALS=14000
export function binomial(n,p){
 const a=new Float64Array(n+1),i=Math.floor((n+1)*p)
 a[i]=1
 const ratio=p/(1-p)
 for(let j=i;j>0;j--)a[j-1]=a[j]*j/((n-j+1)*ratio)
 for(let j=i;j<n;j++)a[j+1]=a[j]*(n-j)*ratio/(j+1)
 const mass=a.reduce((sum,x)=>sum+x,0)
 return a.map(v=>v/mass)
}
export const bench=[.05728,.0718].map(p=>({p,density:binomial(TRIALS,p)}))
export function tails(d,k){
 let left=0,right=0
 for(let i=0;i<=k;i++)left+=d[i]
 for(let i=d.length-1;i>k;i--)right+=d[i]
 return [left,right]
}

// Z dephasing preserves the record law. A applies a diagonal filter and B resets the phase.
export function memoryTrace(n,letters,cut=0) {
 let coherent=false
 return branch(n,letters).map((row,i)=>{
   if(row.letter==='B')coherent=true
   if(i+1===cut)coherent=false
   const d=coherent?bias(row.next):0
   return {...row,coherent,dist:Math.min(1,d),accuracy:.5+.5*Math.min(1,d)}
 })
}
export function reducedHistory(n,i) {
 const z=Z(n-i),u=1/Math.sqrt(1+z),v=Math.sqrt(z)*u
 return {state:{u,v},pWaiting:Z(n)/z,accuracy:Math.min(1,.5+u*v)}
}
export function factor(n){
 const previous=Z(n-1)
 const first=previous/(1+2*previous)
 return {previous,first,total:first*previous,oldDen:denom(n-1),firstDen:denom(n-1)+2n}
}
