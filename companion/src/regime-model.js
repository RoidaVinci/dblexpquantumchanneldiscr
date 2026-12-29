// Normalized examples of the three asymptotic regimes in Theorem 1.
export const ORDINARY=0,DOUBLE=1,PERFECT=2
export const names=['Exponential','Doubly exponential','Finite certainty']
export function classification(h,inSpan){
 if(inSpan||h===1)return ORDINARY
 return h===Infinity?PERFECT:DOUBLE
}
export function bitCount(n,h){
 // 1 + (1+h+...+h^(n-1)); h=1 gives 1+n.
 let sum=0
 for(let j=0;j<n;j++)sum=h*sum+1
 return sum+1
}
export function errors(n,h){
 return [2**(-1-n),2**(-bitCount(n,h)),n>=3?0:n===2?(2-Math.sqrt(3))/4:n===1?.25:.5]
}
export function calls(d,h){
 // Compare exponents to avoid underflow for P <= 10^(-d).
 const needed=d*Math.log2(10)
 let j=0
 while(bitCount(j,h)<needed)j++
 return [Math.max(0,Math.ceil(needed)-1),j,d<=0?0:d===1?2:3]
}
export function numberAt(n,h,curve){
 if(curve===PERFECT&&n>=3)return '0'
 const p=errors(n,h)[curve]
 if(p>=.0001)return +(100*p).toPrecision(4)+'%'
 const e=bitCount(n,curve===ORDINARY?1:h)
 return '2^−'+e.toLocaleString('en-US')
}
