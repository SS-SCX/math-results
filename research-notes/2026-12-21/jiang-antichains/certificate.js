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
