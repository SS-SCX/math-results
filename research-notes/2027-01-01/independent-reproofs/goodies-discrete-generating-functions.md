# Conference-goodies conjecture: entirely discrete generating-function proof
Research note, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested verification; AI reasoning systems principally developed and checked the proofs. Not peer reviewed or Lean-verified. No claim of historical priority or cash award.

This is a companion to [the stochastic-order note](goodies-tail-dominance.md), using discrete formal series rather than Poisson processes or real integrals. The original expectation conjecture is already solved by Correa et al. (arXiv:2602.12523) and Zhou–Wang–Zhang (DOI 10.1287/opre.2025.2228). Whether the stochastic-order strengthening is already implicit in existing work remains unestablished; no claim of the original $100 prize. The formal-series presentation is Lean-friendly, but not an actual Lean verification.

## 1. Discrete functional and exact recursion
Fix K≥2 labels and r≥1. Work in Q[[z]], with P_d(z)=z^d/d! for integer d≥0 and P_d=0 for d<0. Set H_n(z)=sum_{j≥n}P_j(z) for n≥0. Thus H_0=exp(z) as a *formal series*. For stock vector n≥0, define
W_n(z) = sum_i P_{n_i-r}(z) product_{j≠i} H_{n_j}(z).
For any series Q considered below, write [Q]_m=m![z^m]Q. Define the weighted functional
T_K(Q)=sum_{m≥0} [Q]_m / K^{m+1}.
Every Q to which this is applied is a finite linear combination of products of exactly K factors P_d and H_n, containing at least one P_d factor (zero terms allowed). Indeed all expressions below are of this type after formal derivatives are expanded. Such a product's [Q]_m counts words of length m over K labels with designated counts fixed for P_factors and lower bounded for H_factors. In particular, if one fixed count is d≥0, [Q]_m≤binom(m,d)(K−1)^{m-d} for m≥d, and zero for m<d. Thus [Q]_m/K^m→0 and the defining series converges absolutely. Elementary proof of limit/summability: for q=(K−1)/K<1, ratio of consecutive nonzero binom(m,d) q^m tends to q, so eventually bounded above by some q' with q<q'<1 and geometric domination. Linearity of T_K follows.

Interpretation: choose an infinite iid word uniformly over all K labels and ignore exhausted labels. The next accepted label is uniform over the active labels by a geometric-series calculation, so this represents the original discrete process. Event X_n≥r means for exactly one type i, its (n_i-r+1)-th occurrence is later than all other types' n_j-th occurrences; each zero n_j time is treated as 0. Immediately before that occurrence (position m+1), the word of length m has precisely n_i−r occurrences of i, and at least n_j of each other j. Their count is [W_n]_m (summed over i), and each such word followed by i has probability K^{-(m+1)}. Consequently T_K(W_n)=Pr(X_n≥r).

For Lean, no random-word measure is needed: the exact discrete tail recursion uniquely defines P_r(n). When k≥2 nonempty labels, P_r(n)=k^{-1} sum_{j:n_j>0}P_r(n−e_j); for a singleton stock a>0, equals 1_{a≥r}; all-zero 0. We show T_K(W_n) satisfies this recursion algebraically.

Define D_h(Q)=Q'−hQ (formal derivative). D_1(H_n)=P_{n−1} (including D_1 H_0=0), and D_1(P_d)=P_{d−1}−P_d (valid for all integer d with negative P_d=0). Equivalently H_{n−1}=H_n+D_1H_n for n≥1. Product rule D_{h+g}(AB)=(D_h A)B+A(D_g B).

For h=K, since [Q']_m=[Q]_{m+1}, a finite telescoping calculation gives
sum_{m=0}^M [D_K Q]_m/K^{m+1} = [Q]_{M+1}/K^{M+1}−[Q]_0,
so T_K(D_K Q)=−[Q]_0 by the previous exponential bound. For each active j, decreasing n_j by 1 replaces the relevant factor H or P with itself plus its D_1, even when P_{n_i-r} first becomes zero. By product rule,
sum_{j:n_j>0}W_{n−e_j}=k W_n+D_K W_n.
If k≥2, [W_n]_0=0 (each nonzero summand has H_c with some other positive stock c, whose constant term is zero). Thus T_K(W_n) obeys the same recursion when k≥2.
For one active stock a≥r, W=P_d H_0^{K−1}, d=a−r. Its scaled coefficient is binom(m,d)(K−1)^{m−d} for m≥d. Then
T_K(W)=K^{−d−1} sum_{s≥0}binom(s+d,d)((K−1)/K)^s=1,
by the negative-binomial series obtained by multiplying d+1 geometric series (no calculus). If a<r, or all-zero n, W=0. Hence T_K(W_n)=P_r(n) by well-founded induction on total stock. This proves the exact discrete model identity.

## 2. Formal exchange identity and positivity
Let n=(a,b,c_1,...,c_{K−2}), a global largest, a≥b+2. Let n'=(a−1,b+1,c...). Abbreviate
A=P_{a−1}, B=P_b, U=H_a, V=H_{b+1}, D=AV−BU,
G=product H_{c_j},
Gstar=D_{K−2}G=sum_j P_{c_j−1} product_{l≠j}H_{c_l},
S=sum_j P_{c_j−r} product_{l≠j}H_{c_l},
E=P_{a−r}V−P_{b+1−r}U,
D_r=P_{a−r}B−P_{b+1−r}A.
Empty product=1 and sums=0. Zero c factors are H_0 as formal series (not constant!), but D_1 H_0=P_{−1}=0, so Gstar identity still holds. Increasing b and decreasing a makes selected two H product larger by D, since H_b=V+B and H_{a−1}=U+A. The general identity follows by formal rule; the selected final-label terms contribute
P_{a−r}H_b+P_{b−r}U−P_{a−1−r}V−P_{b+1−r}H_{a−1}
=−D_2(E)+2D_r.
The other final-label terms contribute −S D. Thus
W_n−W_{n'} = G(−D_2 E+2D_r)−SD
           =−D_K(GE) + Q,
where Q=2G D_r+Gstar E−SD.
GE is a finite signed sum of allowed products with fixed P factor, its constant term vanishes (a≥2 and b+1≥1, U,V both constant zero). Therefore T_K(D_K(GE))=0 and
P_r(n)−P_r(n')=T_K(Q).   (*)

First, D has coefficientwise nonnegative coefficients. For m<a+b both terms zero because minimal degrees (a−1)+(b+1)=b+a=a+b. For m≥a+b,
[D]_m=binom(m,a−1)−binom(m,b)≥0.
Proof of inequality: b<a−1≤m−b, so symmetric unimodality of binomial coefficients implies it. More explicitly C(m,k) increases up to floor(m/2), and C(m,k)=C(m,m−k), hence any k between b and m−b has coefficient at least C(m,b). Multiplication by m! positive gives the ordinary coefficient sign.

For each nonnegative n define gamma_n=0 if n<r, otherwise (n−1)!/(n−r)!, equal to product of r−1 consecutive factors (empty product1 if r=1); thus gamma_n nondecreasing for n≥0. Key purely polynomial identity
z^{r−1} P_{n−r}=gamma_n P_{n−1}
for all n≥0 (negative P=0). Hence
z^{r−1}D_r=(gamma_a−gamma_{b+1}) AB,
z^{r−1}E=gamma_a D+(gamma_a−gamma_{b+1}) BU,
z^{r−1}S=sum_j gamma_{c_j} P_{c_j−1} product_{l≠j}H_{c_l}.
Substitution yields the following exact formal identity:
z^{r−1} Q =
    (gamma_a−gamma_{b+1})(2 G A B + Gstar B U)
   + D sum_j (gamma_a−gamma_{c_j}) P_{c_j−1} product_{l≠j}H_{c_l}.
All coefficients on RHS nonnegative: H,P have nonnegative coefficients, D justified above, differences of gamma ≥0 by a global largest and a>b+1. Thus every coefficient of Q itself is nonnegative (multiplication by z^{r−1} shifts coefficient indices). No Laurent series or inequalities about formal derivatives needed.
By (*) nonnegative coefficients imply stochastic domination. If 2≤r≤a, then gamma_a>gamma_{b+1}, strictly by factorial ratio product or b+1<r. GAB has a nonzero positive coefficient (H_n all have first nonzero coeff at n, A,B are positive monomials), so Q has at least one strictly positive coefficient. Hence T_K(Q)>0. For r>a both tails vanish; for r=1 both tails equal1 whenever total stock positive by last attendee. K=1 trivial. Iterating largest→smallest exchange with a−b≥2 strictly decreases sum of squares, terminates at balanced vector; balanced stock minimizes all tail probabilities and is unique up to permutation among expectation minimizers.

## 3. Exact rational functional alternative
Every H_n = H_0−sum_{j<n}P_j, so all T_K inputs expand into finite sums of monomials z^d exp(h z) with rational coefficients, d≥0 and integer 0≤h≤K−1 (at least one fixed P factor per product). For such a monomial, using the negative-binomial series,
T_K(z^d exp(h z)) = d!/(K−h)^{d+1}.
Proof: scaled coefficient m! h^{m−d}/(m−d)! = d! binom(m,d) h^{m−d} for m≥d. Sum geometric product as before. Implement T_K as a finite rational computation of symbolic monomial terms, no real improper integrals. To establish coefficientwise sign implies nonnegative evaluation, use geometric domination above and convergent sum, or rational approximation from nonnegative partial sums. In Lean, an EGF can be represented as rational sequence with binomial convolution and shift derivative; multiplication by ordinary z^s corresponds to shifting ordinary coefficients, or equivalently the factorial scaling. Need only binomial arithmetic/unimodality, convolution associativity/product rule via Pascal, negative-binomial/geometric series, and finite induction. No independent exponential-clock process, integration, real derivative, or measure theory required.
