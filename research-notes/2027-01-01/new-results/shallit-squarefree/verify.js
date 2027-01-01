"use strict";
const p="010201202101201020120210",r="01021201021";
const images=["0120212012102120210","1201020120210201021","2012101201021012102"];
let D="0";
for(let step=0;step<2;step++)D=[...D].map(c=>images[+c]).join("");
function check(ok,msg){if(!ok)throw Error(msg);}
function isSquareAt(z,i,q){
 for(let t=0;t<q;t++)if(z[i+t]!==z[i+q+t])return false;
 return true;
}
for(const [s,j] of [[p,6],[r,0]]){
 const z=s+D.slice(j),m=s.length;
 check(z.length>=9*m-1,"length");
 for(let i=0;i<m;i++) for(let q=1;q<=4*m;q++)check(!isSquareAt(z,i,q),[s,i,q].join(","));
 console.log("PASS",s,4*m*m,"comparisons");
}
function free(z){
 for(let i=0;i<z.length;i++)
  for(let q=1;i+2*q<=z.length;q++)if(isSquareAt(z,i,q))return false;
 return true;
}
let visited=0;
function least(z,n){
 visited++;
 if(z.length===n)return z;
 for(const x of "012"){
  if(!free(z+x))continue;
  const t=least(z+x,n); if(t!==null)return t;
 }
 return null;
}
check(least("",24)===p&&visited===26,"lexicographic verification");
for(const [s,a] of [[p,"0"],[p,"1"],[p,"02"],[p,"12"],[p,"22"],[r,"0"],[r,"1"],[r,"2"]])check(!free(a+s),a+s);
console.log("PASS lex certificate (26 nodes) and eight left obstructions");
