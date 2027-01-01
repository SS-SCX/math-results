# A stochastic-dominance proof of the conference-goodies conjecture
Research note, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested verification; AI reasoning systems principally developed and checked the proofs. Not peer reviewed or Lean-verified. No claim of historical priority or cash award.

**Prior work:** The original expectation-minimization conjecture of Gutiérrez and Subercaseaux ([arXiv:2403.03330v1, §7](https://arxiv.org/html/2403.03330v1)) was already solved by Correa, Kiwi, Livanos, E. Solan and R. Solan ([arXiv:2602.12523](https://arxiv.org/abs/2602.12523), first posted February 2026) and independently by Zhou, Wang and Zhang ([SSRN 6039274](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6039274), August 2025; DOI 10.1287/opre.2025.2228). This note records an independent argument for a stochastic-order exchange inequality. Whether this strengthening also follows from the previous proofs has not been established here. The original prize is not claimed.

## Theorem (strict largest-stock exchange, in stochastic order)
For positive integers N,K and any nonnegative integer stocks n=(n_1,...,n_K) totaling N, let X_n be the random number of unhappy attendees in the original uniform-among-nonempty-types model. If a chosen stock a is largest among all stocks and b is another stock with a≥b+2, let n' replace (a,b) by (a−1,b+1). Then for every integer r≥1,
Pr(X_n≥r) ≥ Pr(X_{n'}≥r),
strictly for every 2≤r≤a. Equality at r=1 and r>a is automatic. Therefore the balanced stocks (counts differing by at most 1) minimize X_n in first-order stochastic order and are precisely the minimizers of its expectation. More generally they minimize the expectation of every nondecreasing real function of X_n. This proves the original conjecture for every N,K, including zero stocks. K=1 is trivial.

## 1. Poisson representation
For each type of stock n_i run an independent unit-rate Poisson counting process until its n_i-th arrival. Let T_i be its exhaustion time, Gamma(n_i,1) for n_i>0, and T_i=0 for n_i=0. At each combined event, the next type is uniformly selected among currently nonempty types, because the residual independent exponential clocks all have rate 1; minimum time and index are independent. Memorylessness gives the same property at subsequent events. Thus this process reproduces the original sequential allocation exactly.

Set F_n(t)=Pr(Gamma(n,1)≤t) and f_n(t)=F_n'(t) for n≥1. For zero stock define F_0(t)=1 and f_0(t)=0 on t>0. For t>0,
p_j(t)=e^(−t)t^j/j! for j≥0, and p_j=0 for j<0;
f_n=p_{n−1}, F_{n−1}=F_n+f_n (n≥1).
For a fixed threshold r≥1 define g_n(t)=p_{n−r}(t) for n≥0, so g_n=0 for n<r. Then
g_n'=g_{n−1}−g_n for n≥1, including n=r (p_0'=−p_0).
If n_i≥r, the event that type i is the final type with at least r remaining items is exactly that its (n_i−r+1)-th arrival happens strictly after max_{j≠i}T_j. Events for different i are disjoint: any such event implies T_i>all other T_j. They cover {X_n≥r}. The selected arrival time is Gamma(n_i−r+1,1), of density g_{n_i}, independent of all other exhaustion times. Ties have probability zero between positive times; zero exhaustion times cause no issue. Conditioning on this selected time and taking the product of other CDFs yields
V_r(n):=Pr(X_n≥r)=∫_0^∞∑_{i=1}^K g_{n_i}(t)∏_{j≠i}F_{n_j}(t)dt.      (1)
This identity remains true for one initially positive stock, since zero-stock CDFs are 1. Each integral is bounded by 1 and all factors smooth on t>0.

## 2. Exchange identity
Fix stocks a≥b+2 as in theorem, other stocks c_1,...,c_m≤a. Each function below depends on t>0. Set
A=f_a, B=f_{b+1}, D=A F_{b+1}−B F_a,
G=∏_{j=1}^m F_{c_j},
S_r=∑_{j=1}^m g_{c_j}∏_{l≠j}F_{c_l},
E_r=g_a F_{b+1}−g_{b+1}F_a,
D_r=g_a B−g_{b+1}A.
Empty product=1, empty sum=0. Zero c_j factors equal 1 and their g/f contributions are both zero.

Since F_b=F_{b+1}+B and F_{a−1}=F_a+A, the new product of the two chosen-stock CDFs minus the old product is exactly D. Moreover D≥0 because A/B=[b!/(a−1)!]t^(a−b−1) is strictly increasing in t>0. Integrating A(s)≤(A(t)/B(t))B(s) over 0<s<t shows A(t)F_{b+1}(t)≥B(t)F_a(t). (Strict for t>0.)

Split (1) into terms where the final type is one of the chosen two, and all remaining terms. The old-minus-new integrand for the chosen two before the G factor equals
g_a F_b+g_b F_a−g_{a−1}F_{b+1}−g_{b+1}F_{a−1}
=(g_a−g_{a−1})F_{b+1}+(g_b−g_{b+1})F_a+g_a B−g_{b+1}A
=−g'_aF_{b+1}+g'_{b+1}F_a+D_r
=−E'_r+2D_r.
The other terms give −S_r D because their two CDF factors changed by D. Consequently, by integration by parts,
Δ_r:=V_r(n)−V_r(n') =∫_0^∞[G(−E'_r+2D_r)−S_r D]dt
=∫_0^∞[2G D_r+G' E_r−S_r D]dt.                                      (2)
Indeed E_r(t)→0 at infinity (both g factors decay), and E_r(0)=0 by F_a(0)=F_{b+1}(0)=0 for a,b+1≥1, bounded g. G bounded, all derivatives are finite polynomial-exponential combinations, so integration by parts on [δ,L], then δ→0,L→∞, is justified. In particular |E_r|≤g_a+g_{b+1}, G'≤∑ f_{c_j}≤m, and S_r≤∑g_{c_j}, D≤A≤1, verifying absolute integrability of each term in (2). The formula includes b=0, where F_b=F_0=1 and B=f_1=p_0.

## 3. Nonnegative differential certificate
For positive n define the ratio
L_n(t)=g_n(t)/f_n(t) =
0 if n<r,
[(n−1)!/(n−r)!]·t^(−(r−1)) if n≥r.
For each t>0 this is nondecreasing in n: the factorial ratio is a product of r−1 positive increasing factors for n≥r, with the empty product 1 for r=1. Hence since a is largest, for every positive c_j and b+1≤a, L_{c_j}≤ L_a and L_{b+1}≤L_a.

By product differentiation and g_c=L_c f_c for positive c:
G'=∑_j f_{c_j}∏_{l≠j}F_{c_l},       S_r≤L_a G'.
The following identities give the sign exactly:
D_r=AB(L_a−L_{b+1})≥0,
E_r−L_aD=B F_a(L_a−L_{b+1})≥0.
Since D≥0, (2) therefore yields
Δ_r ≥∫_0^∞[2G AB(L_a−L_{b+1})+G' B F_a(L_a−L_{b+1})]dt ≥0.
An exact decomposition, if preferred, adds the third nonnegative term
D ∑_{j:c_j>0}(L_a−L_{c_j}) f_{c_j}∏_{l≠j}F_{c_l}.
The identity is pointwise on t>0; the sum equals the integrable integrand in (2), so the possible divergence of L_n near zero creates no hidden boundary issue. If 2≤r≤a, then a>b+1 and L_a>L_{b+1} strictly: either b+1<r gives zero on its side, or each of r−1 positive factorial factors strictly increases. G,A,B are strictly positive for every t>0, including when there are zero stocks (their F=1). Thus Δ_r>0 by the first integral term. If r=1, every nonempty allocation has at least the last attendee unhappy, hence V_1=1 for both; if r>a, both probabilities vanish since no pile exceeds a. This establishes the entire stochastic-order transfer.

## 4. Global balance and prize conjecture
Whenever stock spread is at least 2, choose a largest and a smallest stock and apply transfer. The sum of the squared stock sizes decreases by exactly 2(a−b−1)>0, hence the process terminates after finitely many transfers at a vector of spread≤1. Every transfer stochastically decreases X. All balanced vectors are permutations of one another and so have identical laws, proving balanced allocation is globally minimal for every increasing loss function. For expectation use the exact integer identity E[X]=∑_{r=1}^N Pr(X≥r), showing strictly greater expectation for every nonbalanced initial vector. If K=1 no transfer is possible and trivial. If K>N balanced means N copies of1 and K−N zeros; then X=1 deterministically, the universal lower bound. QED.

## Verification status
The crucial assumption is that the donor is a global largest stock; unrestricted Schur-convexity need not hold. The expectation-minimization result is already known; this note is supplied for comparison and possible further mathematical study.
Independent AI-assisted audit checked the arguments, endpoints, derivatives and strictness. Exact rational tail recursion tested sorted positive-stock partitions of N≤27 and all largest-to-smaller applicable transfers and thresholds (333,797 memoized state-thresholds; 3,551,291 cache hits), without reported violations. The computational check is supplementary to the mathematical proof; no Lean kernel check was performed.
