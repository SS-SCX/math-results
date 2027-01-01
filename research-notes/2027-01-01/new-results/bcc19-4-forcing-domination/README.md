# A counterexample to BCC19.4: the forcing domination number of five 11-cycles

Public research draft, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments, code and computational checking. Not peer-reviewed or formally verified in Lean. No global priority, eligibility or award-payment claim.

**Abstract.** We establish the exact value \(f(C_{11}^{\square 5})=3\), contradicting the conjecture \(f(C_{2k+1}^{\square k})=k\) from BCC19.4. The classification of perfect cross tilings of the integer lattice in dimension five is due to Horak and Hromada (2014). The contribution of this argument is an explicit three-point forcing set and an elementary matching lower bound, supplemented by exact enumeration.

## 1. Definition and original problem

A dominating set in a finite graph is a vertex set whose closed neighbourhoods cover the graph. A forcing subset of a minimum dominating set \(D\) is a subset \(T\subseteq D\) such that \(D\) is the only minimum dominating set containing \(T\). The forcing domination number \(f(G)\) is the least cardinality of such a subset, ranging over all minimum dominating sets. BCC19.4, proposed by E. S. Mahmoodian in 2003, asks whether the Cartesian product of \(k\) copies of \(C_{2k+1}\) always satisfies \(f(C_{2k+1}^{\square k})=k\). The answer is negative.

## 2. Classification of the minimum dominating sets

Let \(G=C_{11}^{\square 5}\), identify its vertices with \(V=\mathbb F_{11}^{5}\), and write \(B=\{0,\pm e_1,\ldots,\pm e_5\}\) for the closed neighbourhood of 0. Each neighbourhood has 11 elements, so every dominating set has at least \(11^4\) vertices.

Set \(a=(1,2,3,4,5)\) and \(H=\{x:a\cdot x=0\}\). The values \(a\cdot b\), as \(b\) ranges over \(B\), are all distinct, covering \(\mathbb F_{11}\). Thus every \(x\in V\) has a unique expression \(x=h+b\) with \(h\in H\), \(b\in B\). Therefore \(H\) is a minimum dominating set of size \(11^4\), and any minimum dominating set \(D\) gives a disjoint covering of \(V\) by crosses \(D+B\).

Lift \(D\) periodically to the integer lattice by taking all \(z\in\mathbb Z^5\) with \(z\bmod 11\in D\). This gives a tiling of the integer unit cells of \(\mathbb Z^5\) by translates of the five-dimensional cross. Horak and Hromada, *Tiling R5 by Crosses*, Theorem 13, prove that every such integer-centred cross tiling is a lattice tiling. Consequently the lifted centres form a translate of an additive lattice containing the period lattice \(11\mathbb Z^5\). Reduction modulo 11 shows that \(D\) is an affine subspace of \(V\); its cardinality \(11^4\) implies it is an affine hyperplane
\[
D=\{x:b\cdot x=t\},\qquad b\in V\setminus\{0\},\ t\in\mathbb F_{11}.
\]

The disjoint covering condition says that \(B\) meets each coset of this hyperplane exactly once, so the values \(0,\pm b_1,\ldots,\pm b_5\) exhaust the field. Equivalently, the coordinates of \(b\) are one signed representative each of the five nonzero pairs \(\{\pm1\},\ldots,\{\pm5\}\). Conversely each such hyperplane is a minimum dominating set by the same covering calculation. Normalize \(b_1=1\); multiplication by a nonzero scalar permutes the five sign-pairs, so there are precisely \(4!2^4=384\) normalized normal vectors.

## 3. An explicit three-point forcing set

Take
\[
T=\{0,d,e\},\quad d=(8,0,1,0,0),\quad e=(2,7,0,3,1).
\]
All points lie in \(H\), since \(a\cdot d=11\) and \(a\cdot e=33\) over the integers. If a minimum dominating set \(D=\{x:b\cdot x=t\}\) contains \(T\), then \(t=0\). Normalize \(b_1=1\). From \(b\cdot d=0\) we get \(b_3=-8=3\). The remaining coordinates \((u,v,w)=(b_2,b_4,b_5)\) must use one element from each distinct sign-pair \(\{\pm2\},\{\pm4\},\{\pm5\}\). The condition \(b\cdot e=0\) requires \(w=-2-7u-3v\pmod {11}\). There are only 24 choices for the ordered pair \((u,v)\); the possible computed values of \(w\) are shown below.

| \(u\) | Candidate \(v\), in order | Computed \(w\), in order |
|---:|:---:|:---:|
| 2 | 4, 7, 5, 6 | 5, 7, 2, 10 |
| 9 | 4, 7, 5, 6 | 0, 2, 8, 5 |
| 4 | 2, 9, 5, 6 | 8, 9, 10, 7 |
| 7 | 2, 9, 5, 6 | 9, 10, 0, 8 |
| 5 | 2, 9, 4, 7 | 1, 2, 6, 8 |
| 6 | 2, 9, 4, 7 | 5, 6, 10, 1 |

Only \((u,v,w)=(2,4,5)\) uses three distinct required sign-pairs. Hence \(b=a\) and \(D=H\). Thus \(f(G)\leq3<5\).

## 4. A matching lower bound

No pair of vertices in any minimum dominating set can force it. By translation, write that set as \(b\cdot x=0\) and the pair as \(0,d\). We split into three cases.

1. If \(d_j=0\) for some coordinate, change the sign of \(b_j\) alone. The new admissible normal still annihilates \(d\); it is not a scalar multiple of \(b\) because every other (nonzero) coordinate is unchanged.
2. If \(d\) has no zeros but \(d_i=\pm d_j\) for distinct indices, use the signed transposition of those coordinates fixing \(d\). Apply this orthogonal transformation to \(b\). The new vector still annihilates \(d\), but the two swapped coordinates of \(b\) occupy distinct sign-pairs. The three unchanged nonzero coordinates rule out scalar equivalence.
3. Otherwise \(d\) itself is a signed permutation of \(a\). Apply a signed permutation carrying \(d\) to \(a\). In these coordinates both \(a\) and \(c=(2,1,3,-4,5)\) are admissible normal vectors annihilating \(a\): their scalar products with \(a\) are 55 and 22 respectively. They are not scalar multiples. Transforming back gives two distinct minimum dominating sets containing the original pair.

A set of zero or one vertex also cannot force a minimum dominating set, since it could then be extended to a forcing pair inside that set. Thus \(f(G)\geq3\). Combining both bounds proves \(f(C_{11}^{\square5})=3\), contradicting BCC19.4 at \(k=5\).

## 5. Exact independent verification

The following simple Python code independently enumerates all 384 normalized normal vectors and all 14,640 nonzero differences in \(H\). It confirms that the three-point certificate has exactly one compatible normal, whereas every pair within \(H\) has at least 24 possible normalized normals. The lower bound above does not rely on this computer check.

```{.python}
from itertools import permutations, product
from collections import Counter
p = 11
a = (1,2,3,4,5)
N = [(1,) + tuple(s*t%p for s,t in zip(signs,q))
     for q in permutations((2,3,4,5))
     for signs in product((1,-1), repeat=4)]
dot = lambda u,v: sum(x*y for x,y in zip(u,v))%p
T = [(0,0,0,0,0), (8,0,1,0,0), (2,7,0,3,1)]
assert len(set(N)) == 384
assert all(dot(a,t)==0 for t in T)
assert [b for b in N if all(dot(b,t)==0 for t in T)] == [a]
C = Counter()
for v in product(range(p), repeat=4):
    d = ((-sum((i+2)*x for i,x in enumerate(v)))%p,) + v
    if any(d):
        C[sum(dot(b,d)==0 for b in N)] += 1
assert sum(C.values()) == 14640 and min(C) == 24
print(sorted(C.items()))
```

## Attribution and review status

Shan Chenxi (City University of Hong Kong) directed the research and requested independent checking. AI reasoning agents principally developed the mathematical argument and computational verification, and the proof was independently cross-checked using both symbolic reasoning and exact enumeration. No claim is made that the student personally derived or manually verified the entire proof. Original BCC19.4 carried a historical prize of 1,000,000 Iranian rials. Its current administration, eligibility and award status remain unconfirmed.

## References

1. P. J. Cameron, *Problems from the Nineteenth British Combinatorial Conference*, BCC19.4 (2003), proposed by E. S. Mahmoodian. <https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/bccp19.pdf>.
2. P. Horak and V. Hromada, *Tiling R5 by Crosses*, Discrete & Computational Geometry **51** (2014), 269–284, especially Theorem 13 (integer-centred cross tilings are lattice tilings). DOI: <https://doi.org/10.1007/s00454-014-9569-6>; <https://arxiv.org/abs/1206.4436>.
