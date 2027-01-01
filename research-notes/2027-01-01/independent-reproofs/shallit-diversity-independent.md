# An explicit binary sequence of optimal logarithmic diversity

Research note, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested verification; AI reasoning systems principally developed and checked the proofs. Not peer reviewed or Lean-verified. No claim of historical priority or cash award.

**Status: previously solved; independent verification note only.**

The sponsor's official updates page https://cs.uwaterloo.ca/~shallit/talks.html (2000 section, updated through 2026-12) states independent LLM-assisted solutions by Laurenz Thümmler on Sept 4, 2026 and Lakshya Shastri with Floyd James Korzan II on Sept 7, 2026. The present independently reconstructed argument is retained only as a mathematical note. The 2023 formal Badziahin–Shallit paper DOI 10.5802/jtnb.1236 predates these solutions.

## Original prize and status

Jeffrey Shallit, “Ten Problems I Can't Solve”, Problem 9, page 18: https://cs.uwaterloo.ca/~shallit/Talks/pmc2.pdf#page=18. Explicit binary sequence with diversity measure $O((\log r)^c)$; original stated prize $10. This is a solution with $c=1$, and a random-access bit algorithm polynomial in bit length. The official update confirms prior solutions; no prize is claimed.

Shallit, Automaticity IV: Sequences, Sets, and Diversity, JTNB 8 (1996), 347–367, Theorem 24 proves almost sure logarithmic diversity, then states that no explicit example is known: https://jtnb.centre-mersenne.org/item/10.5802/jtnb.173.pdf . Badziahin–Shallit, Badly approximable numbers, Kronecker's theorem, and diversity of Sturmian characteristic sequences, arXiv:2006.15842, §4 (2020), repeats the question and obtains polynomial diversity for Sturmian sequences: https://www.numdam.org/item/10.5802/jtnb.1236.pdf . Targeted publication searches initially missed the author's much more recent announcement; the official update takes precedence, so this is NOT a new result.

## Theorem

There exists an explicitly defined binary sequence $(s_i)_{i\ge0}$ such that for every integer $r\ge2$ and $0\le a<b<r$, one can compute an integer $0\le n<8\lceil\log_2 r\rceil$ with $s_{rn+a}\ne s_{rn+b}$. Both the bit function and witness function run in polynomial time in the binary input length. Moreover logarithmic diversity is asymptotically optimal among all binary sequences.

For each integer $k\ge1$, set
$$S_k=\sum_{h=1}^{k-1}h2^{h+1}=(k-2)2^{k+1}+4.$$
In particular $S_1=0$. Partition the nonnegative integers into successive stages $[S_k,S_{k+1})$. Partition stage $k$ into $k$ consecutive blocks $B_{k,j}$ of length $L_k=2^{k+1}$, for $0\le j<k$:
$$B_{k,j}=[S_k+jL_k,S_k+(j+1)L_k)\cap\mathbb Z.$$

For $i\in B_{k,j}$ define
$$s_i=\lfloor i/2^j\rfloor\bmod2.$$

Fix $r,a,b$. Let $k=\lceil\log_2 r\rceil$ so $2^{k-1}<r\le2^k$; let $d=b-a$ and $j=v_2(d)$. Since $0<d<r\le2^k$, $0\le j<k$.

Put $A=S_k+jL_k$ and $n=\lceil(A-a)/r\rceil$. Because $A\ge0$ and $a<r$, $n\ge0$. By the defining property of the ceiling,
$$A\le rn+a<A+r,\qquad A<rn+b<A+2r\le A+L_k.$$
Both indices thus belong to $B_{k,j}$. Write $rn+a=q2^j+t$ with $0\le t<2^j$. Since $d/2^j$ is odd, the quotients of $rn+a$ and $rn+b$ on division by $2^j$ differ by an odd integer. Their $j$-th bits differ, proving the claim.

Also $rn+b<S_{k+1}$. For $k\ge2$,
$$n<S_{k+1}/r< 8(k-1)+4/2^{k-1}\le8k.$$
For $k=1$, $r=2,a=0,b=1,n=0$, so the bound holds.

To compute $s_i$, identify the unique $k$ with $S_k\le i<S_{k+1}$, then $j=\lfloor(i-S_k)/2^{k+1}\rfloor$. For $k\ge2$, $S_k\ge 2^{k-1}$ (including $k=2$), so the loop examines $O(\log(i+2))$ stages and only $O(\log(i+2))$-bit integers. Witness computation uses one power of two, valuation, and integer division, all also polynomial bit complexity.

For optimality, if every pair of residue classes mod $r$ differs at some $n\le M$, the $r$ different column vectors of length $M+1$ yield $r\le2^{M+1}$. Therefore $M\ge\lceil\log_2r\rceil-1$.

## Executable reference

```python
def S(k):
    return ((k-2) << (k+1)) + 4

def s(i):
    assert i >= 0
    k = 1
    while i >= S(k+1):
        k += 1
    j = (i-S(k)) >> (k+1)
    assert 0 <= j < k
    return (i >> j) & 1

def witness(r,a,b):
    assert 0 <= a < b < r
    k = (r-1).bit_length()
    d = b-a
    j = (d & -d).bit_length()-1
    A = S(k) + (j << (k+1))
    n = (A-a+r-1)//r
    return n
```

The proof holds without finite testing. For a systematic independent computational check, construct the sequence explicitly block by block, and test the witness against that independently generated array rather than relying on only the above bit function.
