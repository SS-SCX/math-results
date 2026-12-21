# At most 78 modes for a three-component bivariate Gaussian mixture

**Theorem.** A mixture of three Gaussian densities on $\mathbb R^2$, with arbitrary means, positive-definite covariance matrices, and positive weights, has at most **78 local maxima**, including degenerate ones.

Kabata, Matsumoto and Okuno construct an example with seven modes. The exact maximum remains open. Our upper bound refines Pang's ratio and Khovanskii–Rolle argument in this particular dimension: a determinant factor lowers an algebraic degree, and the three two-component boundary problems supply explicit bounds on the contour correction.

## Reduction and degree drop

Let $K_i=\Sigma_i^{-1}$, $f_i$ denote the component density, and $t_i=w_i f_i(x)/(w_3f_3(x))>0$ for $i=1,2$. Put
$
A=K_3+t_1K_1+t_2K_2,\quad b=K_3\mu_3+t_1K_1\mu_1+t_2K_2\mu_2,\quad D=\det A,\quad x(t)=A^{-1}b .
$
On the positive quadrant $D>0$. As in Pang §3.1, critical points correspond bijectively, preserving nondegeneracy, to roots of $F_i=\log t_i-\log(w_i f_i(x(t))/(w_3f_3(x(t))))$. This is weight independent except for the additive constants in $F_i$. Let $g_i=K_i(\mu_i-x(t))$, so $t_1g_1+t_2g_2+g_3=0$, and $\partial_jx=A^{-1} g_j$. Write $X=D[g_1-g_3,g_2-g_3]$, $Y=D[g_1,g_2]$, $T=\operatorname{diag}(t_1,t_2)$. $X,Y$ have polynomial entries of degree $\le2$. The matrix whose rows are $R_i=t_iD^3\nabla F_i$ is
$
R=D^3I-TX^\top\operatorname{adj}(A)Y.
$
Using $\det\operatorname{adj}(A)=D$ in dimension two, the cleared determinant can be divided by the positive $D$, yielding a polynomial of degree at most ten:
$
P=\frac{\det R}{D}=D^5-D^2\operatorname{tr}(TX^\top\operatorname{adj}(A)Y)+t_1t_2\det X\det Y.
$
Thus $P$ has the same sign as $\det DF$ in the quadrant. Set $Q=\det(\nabla P,R_1)$, with row convention; $\deg Q\le15$. The following planar Rolle argument uses the sign of this reduced polynomial directly. This avoids assuming that the quotient can be substituted into the regular-level recurrence in Pang's Lemma 3.1.

We first work with generic component parameters: for each of the three pairs with a fixed orientation, after whitening the reference covariance, the two eigenvalues $\lambda_1<\lambda_2$ of the other precision are distinct and different from 1, and both coordinates of the mean difference in the eigenbasis are nonzero. This is open dense: discriminant and determinant constraints are finite proper algebraic constraints on precisions, and for each fixed generic triple the forbidden mean choices are a finite union of linear hyperplanes.

## Two-Gaussian boundary lemma

For a pair, after coordinates make the reference precision $I$ and mean $0$ and diagonalize the other precision, let $s>0$ be the density ratio coordinate, $\Delta(s)=(1+\lambda_1s)(1+\lambda_2s)$. The scalar $F$ in these variables obeys
$
F'(s)=\frac1s-(1+s)\sum_{j=1}^2\frac{c_j}{(1+\lambda_js)^3}
=\frac{H(s)}{s\Delta(s)^3},\qquad c_j=\lambda_j^2\mu_j^2>0.
$
Indeed $x_j(s)=s\lambda_j\mu_j/(1+s\lambda_j)$, $x'_j(s)=\lambda_j\mu_j/(1+s\lambda_j)^2$, and the score difference in that coordinate is $(1+s)\lambda_j\mu_j/(1+s\lambda_j)$.
The polynomial
$
H(s)=\Delta(s)^3-s(1+s)
 [c_1(1+\lambda_2s)^3+c_2(1+\lambda_1s)^3]
$
has degree six, positive leading coefficient, and $H(0)=1>0$. Put $a=-1/\lambda_1 < b=-1/\lambda_2 <0$. At these arguments the signs are $-\operatorname{sgn}(1+a)$ and $+\operatorname{sgn}(1+b)$. If both eigenvalues are greater than 1, compare $-\infty,a,b$; if both are less than 1, compare $a,b,0$; if they straddle 1, compare $a,-1,b$, using $H(-1)<0$ in the last case. Each case gives two distinct strictly negative roots. Hence there are at most four positive roots counted with multiplicity, and at most five roots of $F(s)=\eta$ for any $\eta$, by Rolle. These statements transfer to the original coordinates with positive constant determinant factors. In particular any scalar polynomial written below as the pair numerator $H$ means this numerator in original coordinates, possibly a strictly positive constant multiple.

## Rectangle boundary control

Enclose any finite chosen set of nondegenerate original roots in the interior of a rectangle $\mathcal R=[0,M]\times[0,B]$, with $B$ chosen large first and $M$ chosen later. The smooth functions $F_i$ are used only in the positive quadrant, except that $F_1$ extends smoothly across the bottom $t_2=0,t_1>0$. The polynomials $P,Q$ are defined everywhere. On the quadrant $x(t)$ is uniformly bounded: divide $A,b$ by $1+t_1+t_2$, use $\lambda_{\min}(A/(1+t_1+t_2))\ge\min_i\lambda_{\min}(K_i)>0$, and bound the normalized $b$ by $\max_i\|K_i\mu_i\|$. Therefore $F_1-\log t_1$ is bounded. For $\eta_1$ near zero, all $F_1=\eta_1$ points have $t_1$ in a fixed compact positive interval, uniformly in $t_2$. Take $M$ outside this interval. On the bottom there are at most five $F_1=\eta_1$ points by the pair lemma for 1:3, and $\eta_1$ may be chosen transverse here. On the top, $x(t_1,B)\to\mu_2$ in $C^1$ on the compact $t_1$ interval, and hence $\partial_1F_1=1/t_1+o(1)>0$ for large $B$. Thus at most one transverse point on top. There are none on the left and right, so $\{F_1=\eta_1\}\cap\mathcal R$ is a compact smooth one-dimensional manifold with no more than three interval components; additional components may be circles.

For small generic $\delta$, the compact algebraic level $\{P=\delta\}\cap\mathcal R$ has at most six interval components. On bottom or left, the determinant formula reduces to $P=\Delta^2 H$ for pair 1:3 or 2:3, because the other $t$ is zero. Thus there are at most four crossings per side for small $\delta$: at each positive zero of multiplicity $d$, the $d$-th derivative is bounded away from zero in a small interval and hence no level of $P$ crosses more than $d$ times there; outside these intervals there is a uniform gap. The constant endpoint at $(0,0)$ is positive, and the remaining ends can be chosen beyond all positive pair roots.

For the top, set $t_1=Bu,t_2=B$. As polynomials in $u$, $B^{-10}P(Bu,B)\to \Delta_\infty^2H_{1:2}(u)$, where $\Delta_\infty=\det(K_2+uK_1)$. To see the identity use limiting $x=(K_2+uK_1)^{-1}(K_2\mu_2+uK_1\mu_1)$, and the polynomial limits of the entries scaled by their degrees: $Y_2=-uY_1$, hence $\det Y=0$ and the trace becomes $u(X_1-X_2)^\top\operatorname{adj}(K_2+uK_1)Y_1$, exactly the scalar derivative numerator contribution for pair 1:2. Here $X_1-X_2=\Delta_\infty(g_1-g_2)$. The limiting polynomial has degree ten with positive leading and constant coefficients. Under the change $v=u/(1+u)$ multiply the scaled polynomial, including the shifted constant $B^{-10}\delta$, by $(1-v)^{10}$. It converges with all derivatives to the compactified limit on $[0,1]$ as $B\to\infty$ uniformly for bounded $\delta$, and neither endpoint is a zero. Repeat the multiplicity argument there to bound top crossings by four for large $B$. Finally for $t_1=M$ large with $0\le t_2\le B$ fixed, $x=\mu_1+O(M^{-1})$, $D\sim\det(K_1)M^2$, $X=O(M^2)$, $Y_1=O(M)$, $Y_2=O(M^2)$, so $P=D^5+O(M^9)>0$ uniformly. Choose $M$ so that there are no right-side crossings for small $\delta$. The boundary therefore has no more than twelve points. Sard gives transversality to each face, interior regularity, and no corner crossing by choosing $\delta$ away from finitely many corner values. Thus the bound of six intervals follows. The use of $t_1=0$ or $t_2=0$ as faces creates no singularity for the polynomial curve.

## Two Rolle steps and projective savings

Choose $\eta_1,\eta_2$ close to zero by Sard so $F_1=\eta_1$ is regular in the interior and on the horizontal faces where defined, all simultaneous roots in the interior are regular, and the chosen original roots persist by the inverse function theorem. Choose $\eta_2$ avoiding the finitely many top $F_1$-crossing values. Near $t_2=0$, $F_2-\log t_2$ is uniformly bounded by the same bound on $x$, so its finite-level solutions stay away from this face. All simultaneous roots in the rectangle thus form a finite set of interior simple roots (compactness and isolation). Orient the first curve by the rotated gradient of $F_1$. At its ordered $F_2$-roots the derivative of $F_2$, hence $P$, alternates sign. The assertion on circles includes the returning arc between last and first, since all roots are simple. Pick a single $\delta$ sufficiently small to preserve the opposite signs on each side of these arcs, simultaneously regular for $P$ restricted to this curve away from boundary and for $P$ as above, and avoiding finitely many $P$-values at the first curve's endpoints. Then at least $N-3$ transverse crossings of $F_1=\eta_1$ with $P=\delta$ occur, where $N$ is the number of simultaneous roots (or at least the number originally selected).

Orient the algebraic curve by the rotated gradient of $P$. At its transverse $F_1=\eta_1$ crossings, the sign of the derivative is the sign of $Q=\det(\nabla P,R_1)$ because $R_1$ is a positive multiple of $\nabla F_1$ in the interior. These crossings are finite, stay away from the left edge, and are not on any face. If $F_1$ is undefined at an endpoint, no value there is needed: Rolle uses only the arcs between interior crossings. Choose $\epsilon$ sufficiently small and regular for $Q$ on the algebraic curve, avoiding the finitely many bad values described below. This gives at least $N-3-6=N-9$ regular real intersections $P=\delta,\ Q=\epsilon$ in the interior. The argument requires only enough sign changes at finitely many observed roots, not simplicity of unshifted algebraic roots.

If $\deg Q<15$, Bézout bounds these intersections by at most $10\cdot14=140$, already sufficient. Otherwise the projective count is $10\cdot15=150$ (the degree of $P$ is ten by its top limit). Choose $\epsilon$ to ensure no common complex component: each of the finitely many irreducible factors of $P-\delta$ can divide $Q-\epsilon$ for at most one scalar $\epsilon$. The homogenized pair has no additional common component at infinity since the homogenizations use exact degrees. At infinity work in the chart $u=t_1/t_2,z=1/t_2$. Write $p=P^h(u,1,z)$ and $(r_1,r_2)=R_1^h(u,1,z)$ where entries are homogenized to degree six. Along $z=0$,
$
p(u,0)=\Delta_\infty^2H_{1:2}(u),\qquad
r_2(u,0)+u r_1(u,0)=u\Delta_\infty^3 .
$
The row identity follows immediately from $Y_2=-uY_1$ and the diagonal first part of $R$. Euler's formula for $P^h$ now implies
$
Q^h(u,1,0)=p_u(u,0)(r_2+u r_1)-10p(u,0)r_1 .
$
At each of the two distinct finite points $u_0=-1/\lambda_j$ with $\Delta_\infty=0$, both homogenized shifted polynomials vanish to order at least two along $z=0$; the shifts $\delta z^{10}, \epsilon z^{15}$ do not change these restrictions. Their local ideal is contained in $(z,(u-u_0)^2)$, so the local intersection algebra surjects onto the two-dimensional quotient by that ideal. Each point contributes multiplicity at least two to projective Bézout. At least four intersection units thus lie at infinity, and there are at most 146 affine regular intersections. Consequently $N\le146+9=155$.

## Morse count and arbitrary parameters

For a Morse mixture the gradient is strictly inward on sufficiently large circles: for each term $x^\top K_i(\mu_i-x)<0$ once $\|x\|$ is large, uniformly over the boundary. The normalized gradient on that circle is homotopic to the inward radial vector, which has degree $+1$ in the plane. The gradient zeros of maxima and minima have index $+1$, those of saddles index $-1$. Thus $M_{\rm max}+M_{\rm min}-S=1$ and the total is $2(M_{\rm max}+M_{\rm min})-1$. The 155 critical point bound gives $M_{\rm max}\le78$ for generic Morse mixtures.

For any mixture, finiteness of critical points is established by Okuno arXiv:2608.30334 Theorem 1 (also Améndola–Rodriguez arXiv:2608.28558 by another route). Every mode is strict, since another point attaining the same maximum in a small neighborhood would also be critical. Choose disjoint balls with strict boundary gaps. Sufficiently small changes in all model parameters preserve an interior maximum in each ball by uniform convergence. First perturb components to the open dense pair conditions. After this, perturb weights by independently multiplying the first two by $e^{\eta_i}$ and renormalizing, as in Pang §3.4; that changes $F$ by a constant shift. Sard makes all these critical points Morse, while preserving all chosen maxima. Thus the 78 bound applies without genericity or nondegeneracy assumptions. It is only an upper bound; seven is still the available lower witness.

## References and scope

- [Kabata–Matsumoto–Okuno arXiv:2608.01776v2 §4](https://arxiv.org/html/2608.01776v2#S4) proves at least seven and cites Nguyen's explicit prior 196 bound. Both statements concern unrestricted positive-definite covariance matrices.
- [Pang arXiv:2612.22240v1 §§3.1–3.4](https://arxiv.org/html/2612.22240v1#S3) supplies the root correspondence and asymptotic order and general bound. The degree-10 positive cancellation, optimized rectangle counts, and projective savings here refine its specialized constant, not the asymptotic result.
- [Nguyen arXiv:2605.15531](https://arxiv.org/abs/2605.15531) Corollary 3.13/Table 2 quoted by Kabata et al.; [Okuno arXiv:2608.30334](https://arxiv.org/abs/2608.30334) finiteness. [Okahara–Kobayashi arXiv:2610.15369](https://arxiv.org/abs/2610.15369) shows four modes in the equal-covariance case only and does not overlap the unrestricted upper problem.

## AI use and verification

Generative AI developed the mathematical argument and drafted this note. A separate AI reviewer checked the proof. The complete argument is classical. See the verification scope below for the separate Lean component.


## Verification scope and downloadable material

Lean checks the determinant factorization and the algebraic double roots at infinity given the stated chart relation. The analytic reduction and the count of modes are not formalized.

- [gaussian.lean](gaussian.lean) and [observed log](gaussian.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
