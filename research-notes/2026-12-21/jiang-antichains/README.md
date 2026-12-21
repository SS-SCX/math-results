# Real-rooted antichain polynomials for the boxes [3] × [3] × [n]

**Theorem.** For integers n ≥ 3 the ordinary antichain polynomial P_n of [3] × [3] × [n] is real-rooted if and only if n ≥ 6. For n ≥ 6 it has nine distinct, strictly negative roots. In each of n=3,4,5 its roots are distinct but one conjugate pair is nonreal. This classifies this entire infinite subfamily, not all boxes with shortest side ≥3. The proof combines an exact integral sign check on a finite range with a shifted integer-polynomial positivity certificate for every n≥100. 

**Sources and context.** W. Jiang, *Real stability of layer-refined antichain polynomials for three-chain products with a two-element factor*, [arXiv:2609.10609v1, §7](https://arxiv.org/pdf/2609.10609#page=12), explicitly asks for a classification over all boxes with all sides at least 3. Jiang proves the shortest-side-2 theorem, not this slice. Ding–Dong [arXiv:1905.06692, Example 3.6(a) and Remark 4.4](https://arxiv.org/pdf/1905.06692#page=10) already give the n=3 negative example. The later [arXiv:2609.28983, Thms 3.14 and 3.18](https://arxiv.org/html/2609.28983), provides a *palindromicity* classification for all boxes, while its real-rootedness theorem is for shortest side ≤2. 

## 1. Exact coefficients

Label the nine base sites 0,...,8 in row-major order. An antichain projects injectively to some subset S of those sites. If two comparable distinct sites u<v of this induced poset are selected, their original heights must strictly decrease along u<v, and that condition is sufficient. Reverse all heights to get a strictly order-preserving map f:S→[n].

Sort a map in increasing f-value, breaking ties by decreasing natural label. This produces a linear extension, since comparables have strict value inequality. Conversely let σ be a linear extension of S with k sites and d descents in the natural labels. Its f-sequence must be weakly increasing, strictly increasing at every ascent of σ, and those conditions ensure strictness at comparables: a constant block has strictly decreasing labels, so can never contain a comparable pair ordered according to their increasing natural labels. Sorting recovers σ uniquely. Subtracting cumulative mandatory increases yields the number binom(n+d,k), with the usual zero convention when n+d<k. Consequently a_k(n)=[x^k]P_n(x)=∑_d A[k,d] binom(n+d,k), where A counts linear extensions by descents across all induced k-site subsets. Removing any currently minimal remaining site enumerates these extensions without duplication.

The nontrailing-zero rows A[k,*] are:
```
0: 1
1: 9
2: 36 9
3: 84 64 1
4: 126 195 23
5: 126 330 102 2
6: 84 335 198 15
7: 36 204 197 34 1
8: 9 69 99 31 2
9: 1 10 20 10 1
```
At most nine sites are selected, and assigning reversed heights along the ranks of the base grid uses only five levels, so the degree is exactly nine for n≥5. The replay below independently cross-checks coefficients for n=1..9 by literal height assignment, without using linear extensions.

## 2. Finite Hermite check

For P_n with degree d and a_d>0, form the monic integer polynomial a_d^(d−1)P_n(t/a_d). Its nonleading coefficients are c_j=a_(d−j)a_d^(j−1), and its roots are the roots of P_n multiplied by a_d. Compute Newton sums s_l and the Hermite matrix H=(s_(i+j)) for 0≤i,j<d. For any real coefficient vector whose polynomial is g, the quadratic form is the sum of g(r)^2 over roots with multiplicity. If roots are all real this is positive semidefinite. If all leading minors are positive, Sylvester gives positive definiteness, which implies all roots are real and simple: if a complex pair exists, interpolate on distinct roots with values i and −i at the pair and zero at other roots, to give a real polynomial with a negative quadratic value. Repeated roots make the form singular by the lower-degree polynomial vanishing on all distinct roots. When simple, each nonreal pair contributes one negative direction in real evaluation coordinates, since the pair gives 2(Re(g(r))²−Im(g(r))²).

Bareiss elimination without pivoting gives the exact leading minors; every pivot is nonzero in the stated finite range. At n=3,4,5 the first negative minor has order 2,4,6 and values −246, −4924076230656, −31096546797043108334592 respectively. Each earlier minor is positive and each later minor stays strictly negative; there is exactly one negative LDL pivot since they are successive minor ratios, hence exactly one nonreal conjugate pair. For every n=6,...,99, all nine leading minors are strictly positive. All real roots are negative because all coefficients are nonnegative and the constant term is 1.

## 3. Infinite tail

Set n=100+m. At t_i=p_i/q_i for i=1,...,9, respectively
```
1/2, 1, 2, 57/20, 4, 7, 8, 10, 20
```
the signed evaluation R_i(m)=(−1)^i·9! q_i^9 n^9 P_n(−p_i/(q_i n)) has all ten coefficients strictly positive. The minima of the ten integer coefficients, in order, are
```
40161894, 44472, 73344, 160723958118606, 606336, 1090236, 930432, 129463680, 889422395520.
```
Indeed, compute the coefficient vector by expanding the finite sum over k,d of (−1)^i A[k,d](9!/k!)(−p_i)^k q_i^(9−k) times (100+m)^(9−k) times the product ∏_(j=0)^(k−1)(100+m+d−j). Every operation in the replay is exact integer arithmetic. As P_n(0)=1 and these nine probes are strictly ordered at positive values, the alternating signs on the negative axis give nine distinct negative real roots by the intermediate value theorem.

## 4. Reproducible certificate

The following dependency-free JavaScript reproduces the finite and infinite certificates using exact BigInt arithmetic. It can be run with a recent version of Node.js. An independent check used a 512-state subset recurrence that removes nonempty sets of minimal elements, and used exact Sturm and Hermite tests for the finite range. Both methods agreed.

```javascript
"use strict";
const assert = (c, m) => { if (!c) throw new Error(m); };
const D = 9;
const predecessor = (j, i) => j < i && Math.floor(j/3) <= Math.floor(i/3) && j%3 <= i%3;
const pred = Array.from({length:D}, (_, i) =>
  Array.from({length:i}, (_, j) => predecessor(j,i) ? 1<<j : 0).reduce((a,b)=>a|b,0));
const A = Array.from({length:D+1}, () => Array(D+1).fill(0n));
for (let S=0; S<1<<D; S++) {
  const k = S.toString(2).replace(/0/g,"").length;
  function extensions(left,last,d) {
    if (!left) { A[k][d]++; return; }
    for (let j=0; j<D; j++)
      if ((left & (1<<j)) && !(left & pred[j]))
        extensions(left^(1<<j),j,d+Number(last>j));
  }
  extensions(S,-1,0);
}
function bin(n,k) {
  if (n<k) return 0n;
  let v=1n;
  for (let j=1; j<=k; j++) v=v*BigInt(n+1-j)/BigInt(j);
  return v;
}
function coefficients(n) {
  return A.map((row,k)=>row.reduce((s,w,d)=>s+w*bin(n+d,k),0n));
}
// Cross-check small n without using extensions or binomial coefficients.
for(let n=1; n<=9; n++) {
  const a=Array(D+1).fill(0n), h=Array(D).fill(0);
  function assignments(i,k) {
    if(i===D) { a[k]++; return; }
    h[i]=0; assignments(i+1,k);
    let hi=n;
    for(let j=0;j<i;j++) if(h[j] && predecessor(j,i)) hi=Math.min(hi,h[j]-1);
    for(let v=1;v<=hi;v++){h[i]=v;assignments(i+1,k+1);}
    h[i]=0;
  }
  assignments(0,0);
  assert(a.every((v,k)=>v===coefficients(n)[k]),"literal antichain count mismatch");
}
function hermite(a) {
  while(a.at(-1)===0n)a.pop();
  const d=a.length-1,c=[1n],s=[BigInt(d)];
  for(let j=1;j<=d;j++)c[j]=a[d-j]*a[d]**BigInt(j-1);
  for(let k=1;k<=2*d-2;k++){
    s[k]=k<=d ? -BigInt(k)*c[k] : 0n;
    for(let j=1;j<=Math.min(d,k-1);j++)s[k]-=c[j]*s[k-j];
  }
  const B=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>s[i+j]));
  const minors=[]; let previous=1n;
  for(let k=0;k<d;k++){
    const pivot=B[k][k]; minors.push(pivot);
    assert(pivot!==0n,"zero Bareiss pivot");
    for(let i=k+1;i<d;i++)for(let j=k+1;j<d;j++){
      const num=B[i][j]*pivot-B[i][k]*B[k][j];
      assert(num%previous===0n,"nonexact Bareiss division");
      B[i][j]=num/previous;
    }
    previous=pivot;
  }
  return minors;
}
const negatives=[-246n,-4924076230656n,-31096546797043108334592n];
for(let n=3;n<=5;n++){
  const M=hermite(coefficients(n)),i=2*(n-2)-1;
  assert(M[i]===negatives[n-3],"exceptional minor mismatch");
  assert(M.every((v,j)=>j<i?v>0n:v<0n),"exceptional signature mismatch");
}
for(let n=6;n<100;n++){
  const M=hermite(coefficients(n));
  assert(M.length===D && M.every(v=>v>0n),"finite positive-definiteness check failed: "+n);
}
function fac(k){let v=1n;for(let j=1;j<=k;j++)v*=BigInt(j);return v;}
function mul(a,b) {
  const c=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));
  return c;
}
function shifted(N,p,q){
  const out=Array(D+1).fill(0n);
  for(let k=0;k<=D;k++)for(let d=0;d<=D;d++)if(A[k][d]){
    let b=[A[k][d]*(fac(D)/fac(k))*(-p)**BigInt(k)*q**BigInt(D-k)];
    for(let j=0;j<k;j++)b=mul(b,[N+BigInt(d-j),1n]);
    for(let j=0;j<D-k;j++)b=mul(b,[N,1n]);
    b.forEach((x,i)=>out[i]+=x);
  }
  return out;
}
const probes=[[1n,2n],[1n,1n],[2n,1n],[57n,20n],[4n,1n],[7n,1n],[8n,1n],[10n,1n],[20n,1n]];
const minima=[40161894n,44472n,73344n,160723958118606n,606336n,1090236n,930432n,129463680n,889422395520n];
probes.forEach(([p,q],i)=>{
  if(i){const [u,v]=probes[i-1];assert(u*q<p*v,"probe order");}
  const sg=i%2?1n:-1n, R=shifted(100n,p,q).map(x=>sg*x);
  assert(R.every(x=>x>0n) && R.reduce((x,y)=>x<y?x:y)===minima[i],"infinite-tail check failed");
});
console.log("PASS: literal count cross-check; n=3,4,5 fail; n=6..99 and all n>=100 pass.");
```

## AI use and verification

Generative AI developed the proof, implemented the exact certificates, and assisted with drafting. An independent AI implementation checked the coefficients and root classification. The exact arithmetic certificates are reproducible; they are not a Lean formalization.


## Verification scope and downloadable material

Exact integer enumeration, Hermite/Sturm checks and a symbolic tail certificate. Lean checks the supplied coefficient-table tail for n≥100; it does not certify the combinatorial enumeration or finite Hermite/Sturm cases.

- [jiang.lean](jiang.lean) and [observed log](jiang.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
