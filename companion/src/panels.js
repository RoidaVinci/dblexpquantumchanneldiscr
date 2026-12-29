import katex from 'katex'
import {film,info} from './story.js'
export const tex=(x,displayMode=true)=>x?katex.renderToString(x,{displayMode,throwOnError:true,strict:'ignore',output:'htmlAndMathml'}):''
export const prose=x=>(x||'').replace(/\$([^$\n]+)\$/g,(_,arg)=>tex(arg,false))
const pdf=(p,t)=>'<a data-pdf="'+p+'">'+t+'<i data-ic="ArrowUpRight"></i></a>'
const proof={
 curves:['Three illustrative rates',String.raw`<p>Theorem 1 classifies the optimal rates for distinct finite-dimensional memoryless channels. The numerical examples isolate the growth laws. The channel pair determines the actual finite-call error.</p>
 <p>Each example starts at $P_0=1/2$ and reaches $P_1=1/4$. Between integer budgets the lines guide the eye. Positive errors occupy a logarithmic scale. Exact zero has its own row because no positive error can reach it on that scale.</p>
 <h3>Exponential</h3>
 <p>Halve the previous error at each call.</p>
 $$P_n=2^{-(1+n)}.$$
 <h3>Doubly exponential</h3>
 <p>Let the first call halve the error once, the next call $h$ times, and the next $h^2$ times. The resulting example has the required base.</p>
 $$P_n=2^{-\left(1+\frac{h^n-1}{h-1}\right)}.$$
 <p>Here $L=(\log 2)/(h-1)$. In general $L>0$ depends only on the two Kraus spans. For the paper’s spin detector $h=2$ and $L=\log 2$. The explicit detector protocol in the film has error $1/[2(2^{2^n}-1)]$. It has its own finite-call values.</p>
 <h3>Finite certainty</h3>
 <p>For a concrete example, compare the identity with a qubit phase rotation by $\pi/3$ per call. Start on the equator. After three calls the two states are orthogonal.</p>
 $$P_n=\tfrac12\left(1-\sin\frac{n\pi}{6}\right),\quad 0\le n\le3.$$
 <p>For larger budgets the test can keep its perfect answer. In general the number of calls to certainty depends on the channels.</p>
 <p class="remark">A target budget is the smallest integer $n$ for which the corresponding example reaches $P_n\le\epsilon$.</p>`],
 classification:['Theorem 1 and height',String.raw`<p>Choose one of two distinct, finite-dimensional memoryless quantum channels with equal probabilities. Between calls, allow arbitrary adaptive operations, ancillary systems and classical records. The environment of the unknown channel is inaccessible.</p>
 <p>Let $P_n$ be the minimum average error over all such tests. The two channels determine two quantities.</p>
 <h3>The identity test</h3>
 <p>Write $\mathcal A,\mathcal B$ for the spans of the two lists of Kraus operators. Form the space of cross products</p>
 $$S=\mathrm{span}\{A^\dagger B:A\in\mathcal A,\ B\in\mathcal B\}.$$
 <p>If the identity $I$ lies in $S$, the error decays exponentially regardless of the height.</p>
 <h3>Height</h3>
 <p>Start with the entire input space $H_0$. At stage $j$ restrict both Kraus spans to $H_j$ and find the operators common to them. Keep the input vectors on which all these common operators vanish.</p>
 $$D_j=\mathcal A|_{H_j}\cap\mathcal B|_{H_j},\qquad H_{j+1}=\bigcap_{D\in D_j}\ker D.$$
 <p>The first index at which $H_h$ is zero is the height $h$. A surviving nonzero space that no longer shrinks gives $h=\infty$.</p>
 <p>When $I\notin S$, height one gives exponential decay. A finite height $h\ge2$ gives $-\log P_n=Lh^n+O(n)$ with $L>0$. Infinite height gives a finite perfect test.</p>
 <p class="remark">The spin detector has height two and excludes the identity from $S$. In the doubly exponential regime, one qubit between calls suffices to attain the leading coefficient.</p>`],
 replay:['Why the signs give no clue',String.raw`<p>After correcting the retained qubit, the two possible states are $u|0\rangle+v|1\rangle$ and $u|0\rangle-v|1\rangle$. In this protocol, the probability of an agreement is</p>
 $$\Pr(A)=u^2\cos^2\theta/2+v^2.$$
 <p>A disagreement has the remaining probability. Neither probability depends on the sign of $v$, and the first printed sign is equally likely to be positive or negative for either letter. So even the complete printed record has exactly the same probability under both orders.</p>
 <h3>Reading the phase</h3><p>Measuring $X$ on the corrected qubit gives accuracy $1/2+|uv|$. The three successive values on BAA are 74.21%, 93.30% and 100%. The probability of this letter history is $2/17$, counting both first signs on each call.</p>
 <p class="remark">The intermediate accuracies describe separate stopping points. Reading the qubit early would change its subsequent state.</p>`],
 phase:['What dephasing removes',String.raw`<p>On the first disagreement the two corrected candidates have opposite off-diagonal entries. Measuring $Z$ and forgetting the result removes those entries, leaving</p>
 $$\begin{pmatrix}u^2&\pm uv\\\pm uv&v^2\end{pmatrix}
 \ \longrightarrow\
 \begin{pmatrix}u^2&0\\0&v^2\end{pmatrix}.$$
 <p>This operation preserves both populations and therefore the probabilities of all subsequent printed records in this protocol. Repeated agreements filter the populations in exactly the same way under both hypotheses. No answer can be recovered on BAA if the phase is erased just after B.</p>
 <h3>How the phase returns</h3>
 <p>On a disagreement only the incoming $|0\rangle$ component contributes. It creates a fresh pair of candidate states. This is why changing the last letter of BAA to B restores the answer even with the earlier dephasing.</p>
 <p class="remark">The replay follows the spin update in Appendix B.2. The projection is an added intervention on this circuit, distinct from losing a printed sign.</p>`],
 tracks:['Why two paths suffice',String.raw`<p>With $r$ future calls, a disagreement prepares the corrected pair</p>
 $$\frac{|0\rangle\pm\sqrt{Z_r}|1\rangle}{\sqrt{1+Z_r}}.$$
 <p>An agreement that follows multiplies the first component by $\sqrt{Z_r/Z_{r-1}}$. After normalization the pair has the same form with $r-1$ in place of $r$. A disagreement prepares that same pair directly.</p>
 <p>Consequently the corrected states at each depth depend only on whether a disagreement has occurred. The all-agreement history leaves $|0\rangle$. With no calls left $Z_0=1$, so the second path ends in orthogonal states.</p>
 <p class="remark">The two paths describe the pairs of possible states. Knowing which path occurred gives no information about the order by itself.</p>`],
 product:['Why 257 and 255?',String.raw`<p>The old three calls leave a probability $Z_3=1/255$ of all agreements. On that history they multiply the common amplitude by $\sqrt{Z_3}$ and leave the other amplitude alone.</p>
 <p>Choose the new first angle so that a disagreement leaves amplitude ratio $\cot\theta/\sqrt2=\sqrt{Z_3}$. Now even if every remaining pair agrees, the memory ends with equal magnitudes and opposite relative signs for the two hypotheses.</p>
 $$\Pr(A\ \text{first})=\frac{\cos^2\theta}{2}
 =\frac{Z_3}{1+2Z_3}=\frac1{257}.$$
 <p>Given that first agreement the memory starts the old sequence in $|0\rangle$. Multiplying by the conditional probability $1/255$ gives $1/65{,}535$. The two sides of the rectangle encode these successive probabilities.</p>`],
 bench:['A two-call prediction',String.raw`<p>Draw the order independently for each trial, keep it fixed across both calls, and decide whether to release the last sign only after receiving the second probe. Withhold it with probability $1/9$. Count invalid trials as errors.</p>
 <h3>Design for a missing sign</h3>
 <p>An intact-optimal strategy has mean error $7.86695\%$ under this loss rule. A protected strategy accepts $3.7184\%$ error with the sign to get $17.3018\%$ without it. Its mean error falls to $5.22768\%$.</p>
 <h3>Calibration limits</h3>
 <p>Allow an absolute shift of 0.005 in each mean, including leakage. Appendix B.6 bounds the protected mean above by $0.05728$. It bounds the mean of any strategy with ideal intact error at most $0.026017$ below by $0.0718$.</p>
 <p>For 14,000 independent, identically distributed trials, the chance of at most $k$ errors is a binomial cumulative probability. The two distributions use these limiting means. A better protected strategy passes more often. A worse unprotected strategy passes less often.</p>
 <p class="remark">This proposed test measures calibrated accuracy. It cannot establish state equality or an asymptotic rate.</p>`],
 detector:['Why certainty is impossible',String.raw`<p>The two settings differ only in the order of the printed signs. An equal pair leaves exactly the same state of any reference under either setting.</p>
 <h3>Could every pair be opposite?</h3>
 <p>Yes. In the three-level description, a probe with no chance of agreement has to live entirely on $|b\rangle$. The two orders then give the same reference state up to a phase. The signs are equally likely under both orders.</p>
 <p>So for any input there is at least one outcome of positive probability with a common state. Follow that outcome. The next operation has the same input under both orders, so we can repeat the argument for any finite number of calls.</p>
 <p class="remark">The probability of this history can be very small. The argument only requires that it stays positive.</p>`],
 memory:['A phase in one qubit',String.raw`<p>Write $\sigma=+1$ when $Z$ comes first and $-1$ when $X$ comes first. Start the memory in $|0\rangle$. At each call encode it into two spins and one retained qubit, in the order shown below.</p>
 $$\begin{aligned}|0\rangle&\to\cos\theta\,|c,0\rangle+\sin\theta\,|b,1\rangle\\|1\rangle&\to |a,1\rangle.\end{aligned}$$
 <p>After the detector prints its pair, multiply the second memory amplitude by the first printed sign. On a disagreement exchange the memory levels as well.</p>
 <h3>Two possible updates</h3>
 <p>For incoming amplitudes $(u,\sigma v)$, the corrected amplitudes are</p>
 $$\begin{aligned} A&:\quad (u\cos\theta/\sqrt2,\ \sigma v),\\ B&:\quad (u\sin\theta,\ \sigma u\cos\theta/\sqrt2).\end{aligned}$$
 <p>The squared length gives the probability of each letter. Divide by the length to get the next state. In this protocol either first sign has half the probability of its letter.</p>
 <p>The best accuracy from the normalized qubit alone is $1/2+|uv|$. A measurement along $X$ attains it.</p>`],
 square:['Why the probability squares',String.raw`<p>Imagine the <em>last</em> disagreement. After that, only equal pairs can occur. Each agreement reduces the amplitude of $|0\rangle$ and leaves the other amplitude alone.</p>
 <p>Suppose there are $\ell$ calls left. Starting from $|0\rangle$, their chance of all agreeing is $Z_\ell$. In amplitude, those same updates multiply the first component by $\sqrt{Z_\ell}$.</p>
 <h3>Work backwards</h3>
 <p>We want both amplitudes to have the same size at the end. The disagreement must therefore leave the magnitude of the second divided by the first equal to $\sqrt{Z_\ell}$.</p>
 $$\frac{\cot\theta}{\sqrt2}=\sqrt{Z_\ell}.$$
 <p>With that angle, the chance of an initial agreement is $\cos^2\theta/2=Z_\ell/(1+2Z_\ell)$. The rest must also agree, giving</p>
 $$Z_{\ell+1}=\frac{Z_\ell^2}{1+2Z_\ell}.$$
 <p>Set $W_\ell=1+1/Z_\ell$. Then $W_0=2$ and $W_{\ell+1}=W_\ell^2$. Guessing on the one unresolved history costs half its probability.</p>
 $$P^{\rm protocol}_n=\frac{1}{2(2^{2^n}-1)}.$$`],
 limits:['Two limits on the alternatives',String.raw`<p>For equal priors let $P$ be the average error. The root fidelity $F$ of the two possible output states satisfies $F\le 2\sqrt P$. Indeed, the final decision can only increase fidelity, and its two error probabilities $\alpha,\beta$ give the upper bound $\sqrt\alpha+\sqrt\beta$.</p>
 <h3>Entangled parallel inputs</h3>
 <p>Use the equivalent output with a letter and a qubit from Appendix B.1. Sum the overlaps of the two unnormalized output vectors with weight 1 on $A$ and $1/3$ on $B$. In the basis $(c,b,a)$ the operator for one call is</p>
 $$A^\dagger A+\tfrac13B_+^\dagger B_-=\mathrm{diag}(\tfrac13,\tfrac13,1).$$
 <p>Its $n$-fold tensor power has smallest eigenvalue $3^{-n}$, even with a reference. Summing absolute overlaps without weights gives at least as much. Thus $F\ge3^{-n}$.</p>
 <h3>Classical feedback</h3>
 <p>At any shared classical history, the next probe is the same for both orders. The new outcome distributions have root fidelity at least $1/3$ by the one-call argument. Sum over histories and iterate to get $F\ge3^{-n}$ again.</p>
 $$P^{\rm par}_n,\ P^{\rm cl}_n\ \ge\ 9^{-n}/4.$$
 <p>The inequality applies to each entire class. It need not be tight at a given call count.</p>`],
 sign:['Why one sign matters',String.raw`<p>For two calls, minimizing average error allows a different choice of angles. The optimum is $P_2\simeq 0.02600323$.</p>
 <p>Let $j$ be the first sign printed on the last call and $x$ the $X$ reading of the qubit before correction. Exchanging the qubit levels does not change an $X$ reading. The phase correction multiplies its value by $j$.</p>
 $$\Pr(jx=\sigma)=1-P_2.$$
 <p>In this realization both signs are individually fair. Averaging over earlier outcomes, each matching pair under $Z$ first has probability $(1-P_2)/2$, and each mismatching pair has probability $P_2/2$. The roles switch under $X$ first. Withholding $j$ leaves each qubit result with probability $1/2$ under either order.</p>
 <h3>A stronger statement</h3>
 <p>The two signs describe a particular readout. Appendix B.4 proves more. In every intact-optimal strategy, losing the sign on call $k$ before anyone can use it leaves the same optimal error as starting afresh with $n-k$ calls.</p>
 $$P_{\rm recovery}=P_{n-k}.$$
 <p>On the final call that gives $P_0=1/2$. The agreement or disagreement letter is still available. Neither raw sign is released. Deleting a sign after using it to correct the qubit has no such implication.</p>`],
 frontier:['The price of a backup',String.raw`<p>An outside observer has access to every system except the prepared second spin pair. The constraint is on the accuracy the observer <em>could</em> achieve, even if they never read the backup.</p>
 <p>For each required accuracy, optimize the two-call strategy subject to this constraint. Appendix B.5 reduces the calculation to six nonnegative weights, with a separate allocation after each first letter.</p>
 <p>For 80% accuracy the intact error rises from about 2.60032% to 3.44845%. The curve uses the numerical points of Figure 2. Values between sampled points are joined for readability.</p>`]
}
proof.compare=proof.limits
const protocol=[
 'Choose a budget $n$ and start the memory in $|0\\rangle$. The two possible print orders have equal prior probability.',
 'With $\\ell$ calls following the present one, use $\\cos^2\\theta=2Z_\\ell/(1+2Z_\\ell)$, where $Z_0=1$. Prepare a fresh spin pair coherently with the memory.',
 'Call the detector once. Keep the first printed sign $j$ and whether the signs agree ($A$) or differ ($B$).',
 'Multiply the second amplitude of the retained qubit by $j$. On a $B$, also exchange its two levels.',
 'After the last correction, measure $X$. The positive result favors $Z$ first and the negative result favors $X$ first.'
]
const notation=[
 ['The setting','The detector privately chooses a random assignment of spins to axes at each call. Its reporting order $\\sigma$ stays fixed. The setting $+1$ means $Z$ first and $-1$ means $X$ first.'],
 ['The record','$A$ means equal signs. $B$ means opposite signs. In either case $j$ is the first printed sign. A history like $BAA$ leaves out these individual signs.'],
 ['The probe','Three orthogonal two-spin states suffice. Write $\\Phi^\\pm=(|00\\rangle\\pm|11\\rangle)/\\sqrt2$ and $\\Psi^+=(|01\\rangle+|10\\rangle)/\\sqrt2$. Then $c=\\Phi^+$, $b=(\\Phi^- - \\Psi^+)/\\sqrt2$ and $a=(\\Phi^- + \\Psi^+)/\\sqrt2$.'],
 ['The incoming spins','In this encoding each spin by itself has state $I/2$. Its Bloch vector is zero, so a measurement along any axis is equally likely to give either sign. The two spins can still be correlated with each other and with the memory.'],
 ['The memory','The corrected candidates are $u|0\\rangle\\pm v|1\\rangle$. Their absolute overlap is $|u^2-v^2|$. Antipodal points on the Bloch sphere are orthogonal.'],
 ['Guessing and error','$Z_n$ is the probability of all agreements in the simple protocol. Its average error is $Z_n/2$. In the final chapter $P_n$ is the minimum error over all strategies, including ones with different angles.']
]
function typeset(s){return s.split('$$').map((part,i)=>i%2?tex(part):prose(part)).join('')}
export function panel(key,entry){
 const links={curves:[[2,'Theorem 1']],classification:[[2,'Theorem 1'],[8,'Appendix A.3'],[14,'Spin detector']],phase:[[15,'Appendix B.2']],tracks:[[15,'Appendix B.2']],product:[[2,'Eq. (4)'],[15,'Appendix B.2']],replay:[[1,'Fig. 1'],[15,'Appendix B.2']],bench:[[20,'Appendix B.6']],detector:[[1,'Eq. (1)'],[14,'Appendix B.1']],memory:[[2,'Eq. (3)'],[15,'Appendix B.2']],square:[[2,'Eq. (4)'],[15,'Appendix B.2']],limits:[[20,'Appendix C.1'],[26,'Appendix C.4']],sign:[[15,'Appendix B.3'],[17,'Appendix B.4'],[18,'Eq. (B8)']],frontier:[[18,'Figure 2'],[19,'Eq. (B9)']]}
 if(key==='protocol')return ['The one-qubit protocol','<ol class="recipe">'+protocol.map(t=>'<li>'+prose(t)+'</li>').join('')+'</ol><p class="remark">This construction costs one qubit between calls. The optional sign-loss epilogue uses a separate two-call optimum.</p>'+pdf(15,'Appendix B.2')]
 if(key==='notation')return ['Notation',notation.map(([h,t])=>'<h3>'+h+'</h3><p>'+prose(t)+'</p>').join('')+pdf(14,'Spin basis and measurement')]
 if(key==='about')return ['About the experiment',
 '<p>Consider a detector that measures two spins along different axes. Can we learn which result it prints first?</p><p>This is an ideal mathematical experiment. The apparatus is a schematic. The curves and probabilities are theoretical predictions. Individual runs are simulated. Finite control precision and noise can change the scaling.</p>'+
 '<p>The many-call construction is evaluated directly from its recurrence. The optional sign-loss epilogue uses the optimized two-call protocol, and the backup data come from Figure 2.</p>'+
 '<h3>The paper</h3><p>'+pdf(1,'Doubly Exponential Quantum Channel Discrimination with One Qubit of Memory')+'</p>'+
 '<details><summary>Software and typeface credits</summary><pre id="credits"></pre></details>']
 const k=entry.kind==='compare'?'limits':entry.kind
 return [proof[k][0],typeset(proof[k][1])+'<h3>In the paper</h3><p class="links">'+links[k].map(([p,t])=>pdf(p,t)).join('')+'</p>']
}
