# A counterexample to Nevai's positive-solution uniqueness conjecture for negative K

**Research draft — 1 January 2027. Project direction: Shan Chenxi.** Shan Chenxi selected the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments, assisted in their drafting and checking, and performed the exact rational computation. This draft is not peer reviewed, and makes no claim of priority or award entitlement.

## 1. The conjecture and result

In *The (xₙ) sequence* (Chemnitz CMS2013, September 2013), lecture slide 30 (PDF p. 82), Paul Nevai conjectures for x₀ ≠ 0 and K < 0 that there is a unique x₁ > 0 for which the recurrence

$$
n=x_n(x_{n+1}+x_n+x_{n-1})+Kx_n,\qquad n=1,2,\ldots
$$

produces an infinite positive sequence.

**Theorem.** For K = −6 and x₀ = 3/2, at least three different positive initial values x₁ produce xₙ > 0 for every n ≥ 1. In particular the stated uniqueness conjecture is false. We do not assert there are exactly three solutions.

## 2. Parity of the first nonpositive term

For fixed K,x₀ and an initial value t > 0, set x₁(t)=t and iterate

$$
x_{n+1}(t)=\frac{n}{x_n(t)}-x_n(t)-x_{n-1}(t)-K
$$

as long as the current term is positive. Stop when the first nonpositive term xₖ is reached. Let E and O be the sets of initial values t whose first nonpositive index k is even or odd, respectively. The sets are disjoint. A value outside both sets yields an infinite strictly positive sequence; every finite step is defined and finite by induction.

**Lemma.** E and O are open in (0,∞).

**Proof.** Fix t₀ in E or O and let k ≥ 2 be its first nonpositive index. The previous terms x₁,…,xₖ₋₁ are continuous and strictly positive in a neighbourhood of t₀ because the finitely many preceding denominators are nonzero. Consequently xₖ is continuous there. If xₖ(t₀)<0, the first exit remains k in a sufficiently small neighbourhood.

Suppose xₖ(t₀)=0. Nearby t with xₖ(t)≤0 stop at k. Along nearby t with xₖ(t)>0, as t approaches t₀ we have

$$
\begin{aligned}
x_{k+1}(t)&=k/x_k(t)-x_k(t)-x_{k-1}(t)-K \longrightarrow +\infty,\\
x_{k+2}(t)&=(k+1)/x_{k+1}(t)-x_{k+1}(t)-x_k(t)-K \longrightarrow -\infty.
end{aligned}
$$

Thus for sufficiently close t in this branch, xₖ₊₁ is positive and xₖ₊₂ negative, so the first exit is k+2. It has the same parity as k. Every sufficiently close t therefore belongs to the original parity set. ∎

**Corollary.** If 0<a<b and the two endpoints have opposite exit parity, some t in (a,b) produces an infinite positive solution.

**Proof.** Otherwise the relatively open sets E∩[a,b] and O∩[a,b] would be disjoint and nonempty, and together cover the connected interval [a,b]. This is impossible. The surviving t cannot be an endpoint. ∎

## 3. Exact witnesses

Fix K = −6, x₀ = 3/2. Exact rational arithmetic gives the following first nonpositive terms.

| Initial x₁ | First index k | Terminal xₖ |
|---|---:|---|
| 1/2 | 3 (odd) | −1/6 |
| 1 | 10 (even) | −47245932032140492833625/11388156301141650547349 |
| 4 | 9 (odd) | −4672825248601965/1171270462855426 |
| 5 | 2 (even) | −3/10 |

The following reproducible Python certificate computes each trace using exact integer fractions and verifies strict positivity before exit. No floating point bounds or finite-prefix approximation of a supposed infinite solution are used.

```python
from fractions import Fraction as F

K, x0 = F(-6), F(3,2)
for t, target in zip([F(1,2), F(1), F(4), F(5)], [3,10,9,2]):
    xs = [x0, t]
    while xs[-1] > 0:
        n = len(xs)-1
        xs.append(F(n)/xs[-1] - xs[-1] - xs[-2] - K)
    assert all(v > 0 for v in xs[1:-1])
    assert len(xs)-1 == target and xs[-1] <= 0
    print(t, target, xs[-1])
```

Applying the corollary to (1/2,1), (1,4), and (4,5) gives three distinct initial values, proving the theorem. Each lies strictly inside a different disjoint interval, and the connectedness argument ensures positive terms at every index, not merely before a fixed cut-off.

## 4. Relationship to prior work and award status

This does not contradict the known theorem for x₀=0 and arbitrary real K, nor the general existence result in Alsulami, Nevai, Szabados and Van Assche (2014), *A family of nonlinear difference equations: existence, uniqueness, and asymptotic behavior of positive solutions*, Journal of Approximation Theory, [DOI 10.1016/j.jat.2014.04.012](https://doi.org/10.1016/j.jat.2014.04.012), Theorems 2.2 and 4.1, [arXiv:1312.2370v2](https://arxiv.org/abs/1312.2370v2). Their Note 5.8 concerns prescribed exact numbers Q>1; this result proves at least three and does not settle the exact-count question.

Nevai's original lecture slide 29 (PDF p. 78) offers €100 for correctly extending the uniqueness proof to K<0. It does not explicitly offer the same amount for a refutation. The proof here disproves the general conjecture; continuing prize availability and eligibility of a refutation or AI-assisted work are to be determined separately. No award is asserted.

**Primary source:** Paul Nevai, *The (xₙ) sequence*, Chemnitz CMS2013, September 2013. [Lecture PDF, prize (p. 78)](https://www-user.tu-chemnitz.de/~potts/cms/cms13/slides/chemnitz_09_2013%3Dnevai%3Dtalk2.pdf#page=78); [conjecture (p. 82)](https://www-user.tu-chemnitz.de/~potts/cms/cms13/slides/chemnitz_09_2013%3Dnevai%3Dtalk2.pdf#page=82).
