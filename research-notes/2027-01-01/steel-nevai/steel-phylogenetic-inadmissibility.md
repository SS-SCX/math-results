# Two inadmissibility results for phylogenetic reconstruction and the role of tie-breaking

**Research draft — 1 January 2027. Project direction: Shan Chenxi.** Shan Chenxi selected the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments and assisted in their drafting and checking. This draft is not peer reviewed and makes no claim of priority or award determination.

## 1. Statement and conventions

We address Mike Steel's 15 March 2006 challenge (original: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjecture2.pdf; archived copy: https://web.archive.org/web/20220131202853id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjecture2.pdf). Let the true model be a fully resolved unrooted tree with four labelled leaves, uniformly distributed root state and independent identically distributed sites on an alphabet of size r. On each edge the transition is tI+(1-t)J/r, with 0<t<1, where J is the all-ones matrix. In particular r=4 is Jukes–Cantor. We compare decision rules taking values in the three resolved labelled quartet topologies, with zero-one loss for the topology. We prove:

(A) If r≥3 and k≥2, maximum parsimony (MP) with uniform random choice among tied topologies is inadmissible.
(B) For each r≥2 and sufficiently large k, maximum likelihood (ML) with uniform random choice among tied topologies is inadmissible, when fitting finite nonnegative branch lengths, or using a likelihood supremum over strictly positive finite branch lengths.
(C) For any fixed finite leaf and site counts, a different MP convention, namely a predetermined total priority order on the topologies, is admissible.

Every strict comparison below holds for strictly positive finite true branches. In (A) the improvement can be made strict for all three true quartet topologies. In (B) it is strict for two true topologies, with the third unchanged; that suffices for inadmissibility. The original challenge does not specify tie-breaking, so (C) is material: (A) and (B) are not claims that every possible implementation is inadmissible.

## 2. Maximum parsimony, two sites

Write T=12|34, U=13|24, W=14|23. For a single site let P_abcd be the probability of the ordered leaf pattern abcd. Choose three distinct states 0,1,2. Define

B0=P_0002-P_0102, B1=P_0012-P_0112,
D0=P_0200-P_0201, D1=P_0210-P_0211.

Let b_i,d_i be the corresponding differences of pattern indicators. On two ordered sites X,Y use Z=b1(X)d0(Y)-d1(X)b0(Y). The eight component patterns are distinct, so Z belongs to {-1,0,1}. Each nonzero event involves only patterns of multiplicities 3+1 or 2+1+1. In either case all three topologies have the same parsimony score: the number of distinct states minus one, attained by giving both internal vertices the repeated state. Replace output probabilities (1/3,1/3,1/3) by ((1+Z)/3,(1-Z)/3,1/3) on these events; leave all other decisions untouched. For k>2 require all additional sites to be 0000, which preserves the tie. The expected Z is B1D0-D1B0.

Let the pendant edge parameters be t_i, q_i=(1-t_i)/r, p_i=t_i+q_i. Under true U, condition on the interior state h on the side containing leaves 2 and 4. The conditional difference at leaves 2,4 with leaf 4 fixed at state 2 is t2 q4 (1_{h=0}-1_{h=1}); swapping the role of the differing leaf yields t4 q2 times the identical contrast. Thus B_i/(t2 q4)=D_i/(t4 q2) for i=0,1, and E_U Z=0.

Under true T, let the central edge parameter be rho. Its two interior states have joint mass alpha 1_{h=l}+beta, where alpha=rho/r and beta=(1-rho)/r². Put
A=p1 p3-q1 q3, C=p1 q3-q1 p3,
M=q3+q4-r q3 q4, N=q1+q2-r q1 q2,
u=beta t1 M/q4, v=beta t3 N/q2.
Summing over the two interior states gives
B0=t2 q4(alpha A+u), B1=t2 q4(alpha C+u),
D0=t4 q2(alpha A+v), D1=t4 q2(alpha C-v).
These identities follow by splitting the joint mass into its common-state and independent-state terms. For example the independent term on the side with two distinct observations is proportional to p3 q4+q3 p4+(r-2)q3 q4=M; the other side is analogous. All denominators and u,v are positive. Consequently,
(B1D0-D1B0)/(t2 q4 t4 q2) = alpha[(A-C)u+(A+C)v]+2uv>0,
since A-C=(p1+q1)t3 and A+C=(p3+q3)t1. Thus true T strictly benefits, true U is unchanged (its expected transferred probability is zero), and true W is unchanged identically. Extra sites multiply gains by the positive P_0000^(k-2). Averaging the construction over cyclic permutations of the three topology roles makes the gain strictly positive for each true topology. This proves (A).

## 3. Maximum likelihood, a common finite star on an open set of data

Identify the alphabet with Z/rZ and let omega=exp(2 pi i/r). Independent edge noise is zero with weight t and uniform with weight 1-t. For any exponent vector (s_i), the Fourier expectation of omega^(sum s_i X_i) vanishes unless the total exponent is zero modulo r; otherwise it is the product of t_e over edges whose downstream exponent is nonzero. Model probabilities p_j(theta) are polynomials in the four pendant parameters a_i and central parameter b for topology j. They extend continuously to [0,1]^5. Fix a in (0,1), and theta0=(a,a,a,a,1); all three give the same full-support star distribution p0.

For a pattern x define
g2(x)=sum_{i<j} Re omega^(x_i-x_j),
g4(x)=(1/6) sum_{S subset {1,2,3,4}, |S|=2} Re omega^(sum_{i in S} x_i - sum_{i not in S} x_i).
Write beta=0 for r=2 and beta=1/3 otherwise. Then E g2 is the sum of six pair correlations a_i a_j times b for opposite sides of the split; E g4=(product a_i)(1-beta+beta b), by the Fourier identity. Let g=g2-(3/a²)g4-3a². At theta0 we have E g=0, every pendant derivative of E g is zero, and the b derivative is (4-3 beta)a²>0.

For small delta>0 the frequency vector f_delta=p0(1+delta g) is strictly positive and sums to one. Define per-site log likelihood L_j(f,theta)=sum_x f(x) log p_j(theta)(x). At (f_delta,theta0) its gradient is delta times the corresponding derivative of E g, since sum_x p_j(theta)(x)=1. Thus the pendant derivatives vanish and the b derivative is strictly positive.

The Hessian at (p0,theta0) is minus the Fisher Gram matrix, strictly negative definite: pair moments alone have rank-five Jacobian. Indeed for split 12|34, infinitesimal log-parameter increments u_i,v in its kernel satisfy u1+u2=u3+u4=0 and u_i+u_j+v=0 for each of four crossing pairs. Subtracting the latter equations gives u1=u2 and u3=u4, hence all increments vanish. By continuity, L_j is strictly concave in a fixed small convex neighbourhood of theta0 for f near p0, for all three splits.

The maximum at f=p0 on the closed cube is unique, by KL divergence and identifiability at this particular distribution: all six pair correlations equal a². Multiplying the two within-split correlations and comparing with a product of two opposite crossing correlations forces b²=1, hence b=1, then each a_i=a. Positive f ensures a maximizer on the cube by upper semicontinuity and compactness. As f approaches p0 every maximizer approaches theta0; otherwise take a compact-convergent subsequence of maximizers outside the neighbourhood. Joint upper semicontinuity gives a second maximizing point at p0, a contradiction. Joint upper semicontinuity is valid even at zeros of p_j: any log term with a positive limiting frequency and vanishing probability tends to minus infinity, while others are bounded above by zero.

Choose delta small enough that all maxima lie in the strict-concavity neighbourhood. There the tangent-plane bound and b≤1 give L_j(f_delta,theta)≤L_j(f_delta,theta0)+delta(4-3 beta)a²(b-1), with strict inequality for theta different from theta0. Hence theta0 is the unique global optimum. By the same compactness argument, for f in a sufficiently small relatively open neighbourhood O of f_delta every maximizer lies near theta0, where its pendant parameters are in (0,1) and partial L/partial b>0 by continuity. Each maximizer therefore has b=1. The likelihood family on this boundary is the same finite star for all three topology labels. Thus for every f in O all three topology-wise maximized values coincide. These optima are attained by finite nonnegative fitted lengths, and are the common suprema if the optimization instead uses strictly positive finite lengths. This establishes a genuine open data region of three-way topology ties without relying on infinite fitted branch lengths.

## 4. A two-site uniform ML improvement in that region

Choose a rational positive frequency vector f_* in O. For every sufficiently large k fix an ordered prefix of k-2 sites whose empirical frequencies converge to f_*. Appending any pair of site patterns alters frequencies by at most 4/k in L1 distance. Thus each such complete alignment lies in O, and ML chooses the three labels uniformly. For one site define h_ij(x)=r 1{x_i=x_j}-1. On the last two sites X,Y let Z=h12(X)h34(Y)-h13(X)h24(Y), bounded in absolute value by 2(r-1)².

The moment identity E h_ij=(r-1) times the product of edge parameters along the i-j path now gives
E_T Z=(r-1)² a1 a2 a3 a4 (1-b²)>0,
E_U Z=-(r-1)² a1 a2 a3 a4 (1-b²)<0
for their respective true pendant and central parameters. Given the designated prefix, change the tie probabilities to (1/3+epsilon Z,1/3-epsilon Z,1/3), with epsilon=1/[6(r-1)²], leaving all other decisions unaffected. The prefix has strictly positive probability and is independent of the last two sites. Hence T and U have strictly increased correct-decision probabilities for every allowed set of true branch parameters on their topologies. W is unchanged. This proves (B). One can average over permutations of sites to make the rule invariant to site order without changing its risk.

## 5. Why a fixed-priority MP convention has the opposite conclusion

Order the finite set of resolved topologies by priorities j=0,...,h-1. For fixed n,k, give every true edge on each topology a common transition (1-t)I+tJ/r with small t>0. For an ordered alignment X let s_j(X) be its minimum total number of state changes on topology j. By summing over all ancestral extensions of all sites,
P_t(X | j)=c_j(X)t^(s_j(X))(1+O(t)), c_j(X)>0.
Indeed each extension with q changes contributes r^(-k)(t/r)^q(1-t+t/r)^(k|E|-q), and the lowest nonzero power has positive coefficient. Give topology j prior mass proportional to t^(j/h). For sufficiently small fixed t>0 the posterior mode is uniquely the topology minimizing s_j(X)+j/h, exactly MP with the fixed priority. The finite number of alignments permits one common t for all X. The prior predictive law has full support because all true edge parameters satisfy 0<t<1. If another rule were pointwise no worse, its Bayes accuracy could not be smaller. Uniqueness of the optimal decision at every alignment and positive predictive probability force that rule to coincide with the priority MP rule on every alignment. Strict improvement anywhere is then impossible. This proves (C).

## 6. Scope and award status

The proof supplies complete affirmative answers under standard uniform random topology ties and the usual ML boundary/supremum convention, with strictly positive finite generating branches throughout. Steel and Zhu's 2013 paper (doi:10.1016/j.mbs.2013.02.003) uses uniform ties for resolved topology choices. If instead ML is required to attain a strictly positive finite fit, it is undefined on the data region above; an extra boundary convention is necessary there. Fixed-priority MP is admissible, whereas no conclusion regarding fixed-priority ML is asserted. Prize availability and eligibility for AI-assisted work are not established by this proof; no award is claimed.
