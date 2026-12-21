const prove = (L,U,M,maxDepth=20,A=1n,B=1n) => {
L=BigInt(L); U=BigInt(U); M=BigInt(M);
const trim=a=>{while(a.length>1 && a[a.length-1]===0n)a.pop();return a};
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const scale=(a,k)=>trim(a.map(x=>x*k)), neg=a=>scale(a,-1n), sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
const addC=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])], subC=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],scaleC=(a,k)=>[scale(a[0],k),scale(a[1],k)];
const mulC=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const det=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
const norm2=a=>add(mul(a[0],a[0]),mul(a[1],a[1]));
let facts=[1n], binom=[[1n]];
const extend=n=>{for(let j=facts.length;j<=n;j++){facts.push(facts[j-1]*BigInt(j));const prev=binom[j-1];binom.push(Array.from({length:j+1},(_,k)=>(prev[k]||0n)+(prev[k-1]||0n)));}};
const positives=p=>{
 const n=p.length-1;
 extend(n); let c=Array(n+1).fill(0n);
 for(let j=0;j<=n;j++)for(let k=0;k<=j;k++)
  c[k]+=p[j]*M**BigInt(n-j)*binom[j][k]*L**BigInt(j-k)*(U-L)**BigInt(k);
 for(let j=0;j<=n;j++){
  let b=0n; for(let k=0;k<=j;k++) b+=c[k]*binom[j][k]*facts[k]*facts[n-k];
  if(b<=0n)return false;
 }
 return true;
};
const zero=[[0n],[0n]],f={m:[[1n],[0n,1n]],c:zero,d:1,s:"f"},g={m:[[-1n],[0n,1n]],c:[[2n],[0n]],d:1,s:"g"};
const T={m:[[-1n,0n,-1n],[0n]],c:zero,d:2,s:"T"},Umap={m:[[1n,0n,-1n],[0n,-2n]],c:zero,d:2,s:"U"};
const comp=(p,q)=>({m:mulC(p.m,q.m),c:addC(scaleC(p.c,2n**BigInt(q.d)),mulC(p.m,q.c)),d:p.d+q.d,s:p.s+q.s});
const pw=[[1n]]; const radiusPower=d=>{while(pw.length<=d)pw.push(mul(pw[pw.length-1],[1n,0n,1n]));return pw[d]};
const pair=(u,v,w,x)=>[comp(u,v),comp(w,x)];
const initial=[pair(f,f,g,f),pair(f,f,g,g),pair(f,g,g,f),pair(T,f,Umap,g),pair(T,g,Umap,f),pair(T,g,Umap,g)];
const validBase=positives(sub([16n*A*A],scale([1n,0n,1n],(2n*A+B)**2n)));
const certificates=[];
for(let idx=0;idx<initial.length;idx++){
 let count=0,end=0,deep=0,fail=null;const list=[];
 const visit=(p,q,depth)=>{
  if(p.d!==q.d)throw Error("unequal dimensions");
  count++;deep=Math.max(depth,deep);
  const pcMinusQc=addC(scaleC(subC(p.c,q.c),2n),subC(p.m,q.m));
  if(positives(sub(scale(norm2(pcMinusQc),B*B),scale(radiusPower(p.d),16n*A*A)))){end++;list.push([p.s,q.s,"disk"]);return true;}
  const c1=det(p.m,subC(q.c,p.c)),c2=det(p.m,subC(addC(q.c,q.m),p.c));
  const c3=det(q.m,subC(p.c,q.c)),c4=det(q.m,subC(addC(p.c,p.m),q.c));
  const check=(x,y)=>positives(x)&&positives(y);
  const signs=[[c1,c2],[neg(c1),neg(c2)],[c3,c4],[neg(c3),neg(c4)]];
  const witness=signs.findIndex(([x,y])=>check(x,y));
  if(witness<0||depth>=maxDepth){fail={depth,p:p.s,q:q.s,reason:witness<0?"segment":"depth"};return false;}
  list.push([p.s,q.s,witness]);
  for(const x of [f,g])for(const y of [f,g])if(!visit(comp(p,x),comp(q,y),depth+1))return false;
  return true;
 };
 const success=visit(...initial[idx],0);certificates.push({idx,count,end,deep,success,fail,list});
}
return {validBase,certificates};
};
let total=0,max=0;
for(let L=860;L<900;L++) {
  const r=prove(L,L+1,1000,25,103n,100n);
  if(!r.validBase||r.certificates.some(c=>!c.success))throw Error("certificate failure "+L);
  for(const c of r.certificates){total+=c.count;max=Math.max(max,c.deep);}
}
if(total!==10680||max!==17)throw Error("unexpected tree counts");
const B0=360000n*100000n;
const x0=(180000n-98195n)*314159n,x1=(180000n-96241n)*314160n;
const lo=2400n*x0*B0**3n-400n*x0**3n*B0-86n*(24n*B0**4n-12n*x0*x0*B0*B0+x0**4n);
const hi=90n*(720n*B0**6n-360n*x1*x1*B0**4n+30n*x1**4n*B0*B0-x1**6n)-100n*(720n*x1*B0**5n-120n*x1**3n*B0**3n+6n*x1**5n*B0);
if (lo<=0n||hi<=0n) throw Error("angle inclusion failure");
