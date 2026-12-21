# A q-super Narayana minor on twelve residue classes

**Theorem.** Let ℓ=n−m≥6 and m≥0 be integers, and D₂=N₂²−N₁N₃ for the unshifted q-super Narayana polynomials of Rodelet–Causse–Tevlin. Then D₂ and its mirror minor D_(ℓ−2) are coefficientwise nonnegative whenever ℓ mod60 is one of 0,1,12,13,21,25,33,36,37,45,48,57. It does not establish all positions, the other residue classes, or the entire conjecture. These happen to be precisely the residue classes where the particular factor U′ below is a polynomial; that is not a necessary condition for D₂ itself. Closest prior short-row result, LO-2026-0535 v2 / Zenodo 25037815, proves full rows ℓ≤17 and all endpoint minors, not these unbounded progressions. Primary original: https://arxiv.org/pdf/2505.09821#page=23, Proposition 16 Eq. (117), and pp. 23–24, row symmetry and conjecture. 

## Decomposition of the minor

Write [r]=(1−q^r)/(1−q), G(a,b) for a Gaussian binomial, T_j=([2m]![2j]!)/([m]![j]![m+j]!), H=T₀/[m+1] (the ordinary nonnegative q-Catalan polynomial). Set Γ_s=q^{s(s+m)}G(ℓ,2s)T_s, and A,B,C,D=Γ₀,Γ₁,Γ₂,Γ₃. The source's Eq. (117) applies to the three relevant k because ℓ≥6. With names a=[ℓ], b=G(ℓ,2), c=[ℓ−2], d=G(ℓ,3), e=G(ℓ−2,2), f=[ℓ−4], the three entries are aA+B, bA+cB+C, dA+eB+fC+D. The six terms, arranged into r0–r4 groups, are
  r0=A²(b²−ad);
  r1=AB(2bc−ae−d);
  r2=AC(2b−af)+B²(c²−e);
  r3=BC(2c−f)−aAD;
  r4=C²−BD.
They follow by direct expansion, without dropping cross terms. The source's (124) symmetry gives the mirror result.

For r0, the fixed-top unshifted Gaussian q-log-concavity theorem is classical (Krattenthaler, Monatsh. Math. 107 (1989), theorem covering a=b=ℓ and k=l=2; https://www.mat.univie.ac.at/~kratt/artikel/q-log.pdf). In contrast the Chen–Wang–Yang q-Narayana statement is shifted in q, not a substitute for the present claim (https://arxiv.org/pdf/0806.1561, Eq. (1.1)). For r1, bc=[3]d and bc−ae=[ℓ][ℓ−2]([ℓ−1]−[ℓ−3])/[2]=q^{ℓ−3}[ℓ][ℓ−2]. Thus 2bc−ae−d=([3]−1)d+q^{ℓ−3}[ℓ][ℓ−2]. For r2, c² contains every ordered pair of parts in the box counted by e after selecting the sorted coordinate order. For 2b−af, af counts ordered u≤ℓ−1, v≤ℓ−5, both ≥0. Ordinary u≤ℓ−2 sorted into a pair in the two-part rectangle defining b has ≤2 preimages; exceptional u=ℓ−1 maps to (v+1,ℓ−2) of the same weight, distinct by v, with at most one ordinary preimage because the second input cannot be ℓ−2. Hence twice b suffices coefficientwise.

For r3, the B,C shift is q^{3m+5} and A,D has four additional powers. Add two to both sorted parts to inject q⁴G(ℓ−4,2) into G(ℓ,2), apply G(ℓ−4,2)G(ℓ,4)=G(ℓ,6)G(6,2), and use
  G(6,2)T₁T₂ = [3][m+3]H T₃
since T₁=[2]H and [m+3]T₃=[6][5]T₂/[3]. The remaining positive factor is bounded below by [m+1][ℓ], because [m+3]≥_q[m+1] and [3](2[ℓ−2]−[ℓ−4])≥_q[3][ℓ−2]≥_q[ℓ]; the convolution of [3] and [ℓ−2] has nonempty support at every exponent 0,...,ℓ−1. This exactly dominates aAD.

For r4, q^{−(4m+8)}r4 is both
  G(ℓ,4)² T₂² − q² G(ℓ,2)G(ℓ,6) T₁T₃
and
  U′ T₂T₃/([2][3]) · ([3][m+3]G(ℓ−2,2) − q²[2][m+2]G(ℓ−4,2)),
where U′=[ℓ]²[ℓ−1]²[ℓ−2][ℓ−3]/([3][4]²[5][6]). To check term by term, substitute T₂/T₃=[3][m+3]/([6][5]) and T₁/T₂=[2][m+2]/([4][3]) and cancel the Gaussian factorials. The bracket is
  [3][m+3](G(ℓ−2,2)−G(ℓ−4,2)) + ([m+3]+q+q²)G(ℓ−4,2),
since [3][m+3]−q²[2][m+2]=[m+3]+q+q². The first Gaussian difference follows from two-part rectangle inclusion. The quotient of a symmetric unimodal polynomial P by a factor [h] is symmetric, and nonnegative when P is nonnegative: write (1−q)P times ∑_(j≥0)q^{jh}. In its lower half, all contributing differences of coefficients of P are nonnegative, including constant coefficient P(0); symmetry handles the upper half. Qin's https://arxiv.org/pdf/2611.38062v1#page=2 Theorem 1.1 is exactly symmetry and unimodality for T_j for every m,j≥0. It does not itself claim the quotient theorem. The Φ₂ valuation of T₃ is m+2−floor(m/2)−floor((m+3)/2)=1 for both parities. The Φ₃ valuation of T₂ is floor(2m/3)+1−floor(m/3)−floor((m+2)/3), giving 1,0,1 by m mod3. Thus T₃/[2] has nonnegative coefficients always. In the first bracket summand cancel [3] directly. In the second use T₂/[3] for m≡0,2, and for m≡1 set j=(m+2)/3 giving ([m+3]+q+q²)/[3]=1+q[j]_{q³}. This proves nonnegativity of the factor multiplying U′ for every ℓ≥6 and m≥0, with no illegal inference from a quotient that is not a polynomial.

## Exactly the 12 residues where U′ is polynomial, and their positivity

The divisor has cyclotomic factors Φ₂³Φ₃²Φ₄²Φ₅Φ₆, with no others. The numerator has at least three Φ₂ factors regardless of parity. It meets the Φ₃ constraint iff ℓ mod3 is 0 or 1, the Φ₄ constraint iff ℓ mod4 is 0 or 1, the Φ₅ constraint iff ℓ mod5 is not 4, and the Φ₆ constraint iff ℓ mod6 is 0,1,2,3. Together these give ℓ mod12 ∈ {0,1,9} and ℓ mod5 ∈ {0,1,2,3}; equivalently the twelve residues stated above. These calculations count multiplicities since each positive [r] contains Φ_d once iff d>1 divides r. All divisors here are monic integer polynomials, so rational polynomial divisibility also gives an integral polynomial quotient.

Useful uniform lemma: if a,b,c,d positive integers, |a−b|≤3, c+d≥4, and [a][b]/([c][d]) is polynomial, it is coefficientwise nonnegative. It is reciprocal of degree a+b−c−d. Its lower-half coefficient series equals 1/((1−q^c)(1−q^d)), since the half-degree is strictly less than min(a,b), and the factors (1−q^a)(1−q^b) do not contribute there. Reciprocity of polynomial quotients follows by taking reciprocals on both sides of the exact factorization. We also use the variant denominator [4][6]/[2], when it divides numerator: multiply the low-half generating series's numerator by (1+q), change denominator to (1−q⁴)(1−q⁶), and the degree bound is unchanged since divisor degree is 7.

For nine residues the following three factors per row multiply to U′. The two numerator lengths differ by ≤3 and each pair denominator has parameter sum at least 4. Their divisibility can be read immediately from the row modulo 60, counting Φ₂,Φ₃,Φ₄,Φ₅,Φ₆ separately. [1]=1.

| ℓ mod60 | factor 1 | factor 2 | factor 3 |
|---|---|---|---|
| 0 | [ℓ][ℓ−1]/([4][5]) | [ℓ][ℓ−2]/([4][6]) | [ℓ−1][ℓ−3]/([1][3]) |
| 21 | [ℓ][ℓ]/([1][3]) | [ℓ−1][ℓ−2]/([4][5]) | [ℓ−1][ℓ−3]/([4][6]) |
| 25 | [ℓ][ℓ]/([1][5]) | [ℓ−1][ℓ−2]/([3][4]) | [ℓ−1][ℓ−3]/([4][6]) |
| 33 | [ℓ][ℓ]/([1][3]) | [ℓ−1][ℓ−1]/([4][4]) | [ℓ−2][ℓ−3]/([5][6]) |
| 36 | [ℓ][ℓ−1]/([1][4]) | [ℓ][ℓ−2]/([4][6]) | [ℓ−1][ℓ−3]/([3][5]) |
| 37 | [ℓ][ℓ−1]/([3][4]) | [ℓ][ℓ−2]/([1][5]) | [ℓ−1][ℓ−3]/([4][6]) |
| 45 | [ℓ][ℓ]/([3][5]) | [ℓ−1][ℓ−1]/([4][4]) | [ℓ−2][ℓ−3]/([1][6]) |
| 48 | [ℓ][ℓ−1]/([1][4]) | [ℓ][ℓ−2]/([4][6]) | [ℓ−1][ℓ−3]/([3][5]) |
| 57 | [ℓ][ℓ]/([1][3]) | [ℓ−1][ℓ−1]/([4][4]) | [ℓ−2][ℓ−3]/([5][6]) |

For ℓ≡12, use [ℓ][ℓ−1]/([4][6]/[2]), [ℓ−1][ℓ−2]/([2][5]), [ℓ]/[4], [ℓ−3]/[3]. The first denominator divides its numerator because ℓ is a multiple of 12; the second does so because ℓ−2 is a multiple of 10; the singles are arithmetic-geometric sums. For ℓ≡13, use [ℓ][ℓ−1]/([4][6]/[2]), [ℓ−2][ℓ−3]/([2][5]), [ℓ][ℓ−1]/([3][4]); divisibility uses ℓ−1 multiple 12 and ℓ−3 multiple 10. The two families multiply to U′ directly.

Finally ℓ≡1: put L=ℓ−1, a positive multiple of 60 because ℓ≥6. Factor
  U′=R · ([L][L−1]/([4][3])) · ([L−2]/[2]),  R=[L][L+1]²/([4][5][6]/[2]).
The middle factor uses the ordinary pair lemma and the last is a geometric sum. The divisor of R has distinct cyclotomic factors Φ₂Φ₃Φ₄Φ₅Φ₆, so it divides [L]. The degree of R is 3L−12 and R is reciprocal. Its power series is (1+q)(1−q^L)(1−q^{L+1})²/((1−q⁴)(1−q⁵)(1−q⁶)). Let P(k)=# {(a,b,c,e): a,b,c nonnegative integers, e∈{0,1}, 4a+5b+6c+e=k}, with P(k)=0 for k<0. Until the midpoint 3L/2−6 all products of distinct negative numerator shifts are too large and the coefficient is P(k)−P(k−L)−2P(k−L−1). Inject the three subtracted populations into P(k) via additions
  (L/4,0,0), (0,L/5−1,1), (2,1,L/6−2)
to (a,b,c), respectively, leaving e unchanged. These add weights L,L+1,L+1 and are individually injective. In the three images, respectively, 4a≥L, 5b≥L−5, and 6c≥L−12. A point in two images would have weight at least 2L−17, strictly greater than the midpoint for L≥60. So the images are disjoint, proving lower-half nonnegativity; reciprocity completes R. This closes all twelve residues.

## Reproducible check of the decomposition

The following exact BigInt implementation directly forms the three factorial-ratio N entries and separately computes the grouped products. It checks 108 cases at ℓ∈{12,13,21,25,33,36,37,45,48,57,60,61}, m=0,…,8; all three N entries, group sum and signs agreed. The finite checks alone do not prove the theorem.

```javascript

const zeros=n=>Array(n).fill(0n), trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a};
const add=(a,b,sgn=1n)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+sgn*(b[i]||0n)));
const mult=(...fs)=>fs.reduce((a,b)=>{const c=zeros(a.length+b.length-1);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)},[1n]);
const q=(d,a)=>[...zeros(d),...a], I=n=>Array(n).fill(1n);
const qr=(up,dn)=>{
 const D=up.reduce((a,j)=>a+j*(j+1)/2,0)-dn.reduce((a,j)=>a+j*(j+1)/2,0);
 const ex=Array.from({length:Math.max(...up,...dn)+1},(_,i)=>i?up.filter(x=>x>=i).length-dn.filter(x=>x>=i).length:0);
 const a=zeros(D+1);a[0]=1n;
 for(let j=1;j<ex.length;j++){
  for(let e=0;e<ex[j];e++) for(let i=D;i>=j;i--)a[i]-=a[i-j];
  for(let e=0;e>ex[j];e--) for(let i=j;i<=D;i++)a[i]+=a[i-j];
 }
 return a;
};
const G=(l,k)=>qr([l],[k,l-k]), T=(m,j)=>qr([2*m,2*j],[m,j,m+j]);
function exact(m,l,k){ const n=m+l;return qr([2*m,n,l],[m,k,n-k,k+m,l-k]); }
const positive=a=>a.every(x=>x>=0n);
const two=[2n];
const rr=[0,1,12,13,21,25,33,36,37,45,48,57], checked=[];
for(const r of rr){
 const l=r>=6?r:60+r;
 for(let m=0;m<=8;m++){
  const [A,B,C,D]=[0,1,2,3].map(s=>q(s*(s+m),mult(G(l,2*s),T(m,s))));
  const [a,b,c,d,e,f]=[I(l),G(l,2),I(l-2),G(l,3),G(l-2,2),I(l-4)];
  const ns=[add(mult(a,A),B),add(add(mult(b,A),mult(c,B)),C),add(add(mult(d,A),mult(e,B)),add(mult(f,C),D))];
  if(!ns.every((n,s)=>add(n,exact(m,l,s+1),-1n).every(x=>x===0n)))throw [m,l,'N'];
  const groups=[mult(A,A,add(mult(b,b),mult(a,d),-1n)),mult(A,B,add(add(mult(two,b,c),mult(a,e),-1n),d,-1n)),mult(A,C,add(mult(two,b),mult(a,f),-1n)),mult(B,B,add(mult(c,c),e,-1n)),add(mult(B,C,add(mult(two,c),f,-1n)),mult(a,A,D),-1n),add(mult(C,C),mult(B,D),-1n)];
  if(groups.some(x=>!positive(x)))throw [m,l,'sgn',groups.findIndex(x=>!positive(x))];
  if(add(groups.reduce((u,v)=>add(u,v),[0n]),add(mult(ns[1],ns[1]),mult(ns[0],ns[2]),-1n),-1n).some(x=>x!==0n))throw [m,l,'D'];
  checked.push([l,m]);
 }
}
console.log({ cases: checked.length, lengths: [...new Set(checked.map(x=>x[0]))], result: "The direct q-factorial values agree. Each group is nonnegative; their sum equals D2." });

```

## AI use and verification

Generative AI developed the proof and drafted this note. Separate AI reviewers checked the symbolic argument and representative cases with exact integer arithmetic. The code is a supplementary check, not a substitute for the proof or a Lean formalization.


## Verification scope and downloadable material

Lean checks the unimodal quotient lemma and a mod-3 identity; the grouped Narayana expansion and residue-class argument are classical.

- [q-narayana.lean](q-narayana.lean) and [observed log](q-narayana.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
