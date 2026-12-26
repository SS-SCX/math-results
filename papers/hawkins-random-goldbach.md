# An additive representation theorem for Hawkins random primes

**Shan Chenxi (research coordinator) · 24 December 2026; public note 27 December 2026**

## Statement and background

Hawkins's random sieve starts with the integers \(2,3,\ldots\). At each stage, select the least remaining integer \(p\), retain it, and independently delete each larger remaining integer with probability \(1/p\). Write \(I_m\) for the indicator that \(m\) is selected.

In [Chance News 9.08, item 16 (2000)](https://chance.dartmouth.edu/chance_news/recent_news/chance_news_9.08.html), a probabilistic version of Goldbach's conjecture is posed: almost surely, every sufficiently large even integer should be the sum of two Hawkins random primes. Related additive questions appear in [Rivoal, *On the distribution of Hawkins' random “primes”*, §4 (2008)](https://rivoal.perso.math.cnrs.fr/articles/randomsieve.pdf).

**Theorem.** Put
$$
R(N)=\sum_{2\le j<N/2} I_j I_{N-j}.
$$
Almost surely, through the entire sequence of positive integers \(N\to\infty\),
$$
R(N)\sim\frac{N}{2(\log N)^2}.
$$
In fact, there is an almost surely finite random variable \(C\) such that
$$
R(N)=\frac{N}{2(\log N)^2}+
\frac{(1-C)N}{(\log N)^3}
+o\!\left(\frac{N}{(\log N)^3}\right).
$$
Consequently every sufficiently large integer, not merely every sufficiently large even integer, has a representation as a sum of two distinct Hawkins random primes.

## 1. A coupling by independent uniforms

Let \(U_m\), \(m\ge2\), be independent uniform random variables on \([0,1]\). Define recursively
$$
q_m=\prod_{\substack{2\le p<m\\I_p=1}}(1-1/p),\qquad I_m=\mathbf 1_{\{U_m\le q_m\}}.
$$
This has the Hawkins law. To see why, attach independent deletion variables to each ordered pair \(p<m\); expose these variables by increasing second coordinate \(m\). Whether each \(p<m\) was selected has already been determined by earlier columns. The new column survives exactly when none of the selected earlier integers deletes \(m\), so its conditional survival probability is \(q_m\). The recursion using independent uniforms realizes precisely these conditional probabilities.

Set \(Y_m=q_m^{-1}\), with \(Y_2=1\), and let \(\mathcal F_{m-1}=\sigma(U_2,\ldots,U_{m-1})\). Then
$$
Y_{m+1}-Y_m=\frac{Y_m I_m}{m-1}.
$$
Since \(E[I_m\mid\mathcal F_{m-1}]=1/Y_m\), the conditional mean increment is \(1/(m-1)\), and its conditional variance is \((Y_m-1)/(m-1)^2\). In particular, \(E Y_m=1+H_{m-2}\), where \(H_k=\sum_{r=1}^k r^{-1}\) and \(H_0=0\).

The process \(M_m=Y_m-1-H_{m-2}\) is a square-integrable martingale relative to \(\mathcal F_{m-1}\). Orthogonality of martingale differences and
$$
\sum_{m=2}^{\infty}\frac{H_{m-2}}{(m-1)^2}<\infty
$$
show that it is bounded in \(L^2\). Thus it converges almost surely and in \(L^2\). Since \(H_{m-2}-\log m\to\gamma\), we obtain
$$
Y_m=\log m+C+o(1)\quad\text{almost surely},
$$
where \(C=1+\gamma+M_\infty\). The corresponding Mertens-type estimate is consistent with the classical results of [Neudecker and Williams (1974)](https://www.numdam.org/article/CM_1974__29_2_197_0.pdf). The short argument above makes the needed estimate self-contained.

## 2. Independent comparison pair counts

Fix any rational \(a\). For all sufficiently large \(m\) define
$$
B_m(a)=\mathbf 1_{\{U_m\le1/(\log m+a)\}}.
$$
At the finitely many indices where the threshold is not in \([0,1]\), use any deterministic threshold in \([0,1]\).

Put \(L=\log N\) and \(J_N=\{j:\lceil N/L^4\rceil\le j<N/2\}\). For sufficiently large \(N\) every \(j\in J_N\) is at least \(2\). The random variables \(B_j(a)B_{N-j}(a)\), \(j\in J_N\), are independent, because their pairs of indices are disjoint. This is the key reason for counting unordered representations and excluding the diagonal.

For \(j\in J_N\), \(t=j/N\), we have uniformly
$$
\frac{1}{(\log j+a)(\log(N-j)+a)}
=\frac1{L^2}-\frac{2a+\log t+\log(1-t)}{L^3}
+O_a\!\left(\frac{(\log L)^2}{L^4}\right).
$$
Indeed both corrections to \(L\) are \(O_a(\log L)\); expand the two reciprocal factors, bounding the quadratic remainder uniformly. There are \(N/2+O(N/L^4+1)\) such pairs. The logarithmic sum satisfies
$$
\frac1N\sum_{j\in J_N}[\log(j/N)+\log(1-j/N)]\longrightarrow
\int_0^{1/2}\log(t(1-t))\,dt=-1.
$$
For completeness, the convergence follows from ordinary Riemann sums away from zero. The contribution near zero is uniformly bounded in absolute value by an integral of \(-\log t\), up to an error \(O(\log N/N)\); that integral tends to zero with the length of the interval. The \(\log(1-t)\) term is continuous on \([0,1/2]\).

Let \(S_N(a)=\sum_{j\in J_N}B_j(a)B_{N-j}(a)\). Combining these estimates gives
$$
\mu_N(a)=E S_N(a)=\frac{N}{2L^2}+\frac{(1-a)N}{L^3}+o(N/L^3).
$$

A standard Chernoff bound for independent Bernoulli variables gives, for \(x=N/L^4<\mu_N(a)\) and sufficiently large \(N\),
$$
\Pr(|S_N(a)-\mu_N(a)|>x)
\le 2\exp[-x^2/(3\mu_N(a))]
\le 2\exp[-c_a N/L^6]
$$
with \(c_a>0\). The last bound is summable over all integers \(N\). By Borel–Cantelli, \(S_N(a)-\mu_N(a)=O(N/L^4)=o(N/L^3)\) almost surely. Taking the intersection over rational \(a\) produces a single probability-one event on which all these asymptotics hold.

## 3. Squeezing the original sieve

On that event, also take \(Y_m-\log m\to C\). For any rational \(a<C<b\), eventually
$$
\log m+a<Y_m<\log m+b.
$$
The shared uniforms therefore give \(B_m(b)\le I_m\le B_m(a)\) for all sufficiently large \(m\). Both endpoints of every pair in \(J_N\) tend to infinity uniformly, so eventually
$$
S_N(b)\le\sum_{j\in J_N}I_j I_{N-j}\le S_N(a).
$$
The number of omitted indices \(2\le j<\lceil N/L^4\rceil\) is \(O(N/L^4)\); they have no effect at the \(N/L^3\) scale. It follows that
$$
1-b\le \liminf_{N\to\infty}\frac{L^3}{N}
\left(R(N)-\frac{N}{2L^2}\right)
\le \limsup_{N\to\infty}\frac{L^3}{N}
\left(R(N)-\frac{N}{2L^2}\right)\le 1-a.
$$
Let the rationals \(a,b\) approach \(C\) from below and above. This proves the second-order formula, and hence the first-order formula and eventual positivity of \(R(N)\). \(\square\)

## Scope, status and attribution

This is a mathematical proof for the Hawkins probability model, not for the usual prime numbers. It does not resolve the classical deterministic Goldbach conjecture. The proof uses standard probabilistic results, including martingale convergence, a Chernoff bound, and Borel–Cantelli. The argument was developed and independently cross-checked using generative AI under Shan Chenxi's research direction; it has not been formally verified in Lean or externally peer reviewed. No claim of historical priority is made. The historical prize's current availability, eligibility and award status are unconfirmed.

## References

- D. Hawkins, *The random sieve*, Mathematics Magazine **31** (1958), 1–3.
- W. Neudecker and D. Williams, [The “Riemann hypothesis” for the Hawkins random sieve](https://www.numdam.org/article/CM_1974__29_2_197_0.pdf), Compositio Mathematica **29** (1974), 197–200.
- [Chance News 9.08](https://chance.dartmouth.edu/chance_news/recent_news/chance_news_9.08.html), July–August 2000, item 16.
- T. Rivoal, [On the distribution of Hawkins' random “primes”](https://rivoal.perso.math.cnrs.fr/articles/randomsieve.pdf), Journal de Théorie des Nombres de Bordeaux **20** (2008), 799–808.
