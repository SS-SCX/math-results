# Equality of generalized Cheeger and \(L^q\) Poincaré constants on convex domains

**Shan Chenxi (research coordinator) · 24 December 2026; public note 27 December 2026**

## Result

In [L. Brasco, *Beyond Cheeger's constant*, Remark 1.2](https://arxiv.org/html/2404.03941#S1.SS3), the author raises the possibility that the generalized Cheeger constant \(h_q\) and the variational constant \(\lambda_{1,q}\) may still coincide on convex domains when \(0<q<1\). We give a complete classification for nonempty open convex domains, and in particular a negative answer to the proposed equality in general.

For an open set \(\Omega\subseteq\mathbb R^N\), use the definitions
$$
h_q(\Omega)=\inf_{\substack{E\Subset\Omega\\E\text{ open, smooth}\\|E|>0}}
\frac{P(E)}{|E|^{1/q}},\qquad
\lambda_{1,q}(\Omega)=\inf_{0\ne u\in C_c^\infty(\Omega)}
\frac{\int_\Omega|\nabla u|}{(\int_\Omega |u|^q)^{1/q}},
$$
where \(P\) denotes the whole-space perimeter. For \(q=1\), \(h_1\) is the usual Cheeger constant.

**Theorem.** Let \(\Omega\subseteq\mathbb R^N\) be nonempty, open and convex, and let \(0<q<1\).
* If \(\Omega\) is bounded, then
  $$
  \lambda_{1,q}(\Omega)=h_q(\Omega)
  \quad\Longleftrightarrow\quad
  h_1(\Omega)=\frac{P(\Omega)}{|\Omega|}.
  $$
  In the equality case both constants have value \(P(\Omega)/|\Omega|^{1/q}\).
* If \(\Omega\) is unbounded, both constants are zero.

Thus the equality on a bounded convex domain is independent of the choice of \(q\in(0,1)\). It is equivalent to the domain being self-Cheeger in the ordinary sense. In particular, every open square is a counterexample for every \(q\in(0,1)\).

## 1. Relaxation on bounded convex domains

Suppose first that \(\Omega\) is bounded. We may use nonnegative whole-space \(BV\) functions vanishing almost everywhere outside \(\Omega\), with the total variation \( |Du|(\mathbb R^N)\) in the functional quotient. Likewise the set infimum may be taken over finite-perimeter sets \(E\subseteq\Omega\) up to null sets. Here are the approximation details.

Choose \(x_0\in\Omega\) and \(r>0\) with \(B(x_0,r)\subseteq\Omega\). For each \(\delta\in(0,1)\), the homothety \(T_\delta(x)=x_0+(1-\delta)(x-x_0)\) carries \(\overline\Omega\) into a compact subset of \(\Omega\) at distance at least \(\delta r\) from its complement. This follows from convexity, by taking convex combinations of a point of \(\overline\Omega\) with points of \(B(x_0,r)\). The homothetically transformed zero extension of a \(BV\) function converges in \(L^1\), and its total variation is \((1-\delta)^{N-1}|Du|(\mathbb R^N)\). The analogous assertions for a set indicator follow immediately. After this contraction, convolve with nonnegative smooth mollifiers supported in a smaller ball than the distance to the boundary. The mollified functions converge strictly in \(BV\) (convergence in \(L^1\) and of total variation): convolution gives the upper bound on total variation, and lower semicontinuity gives the reverse limit bound. Moreover, because the domain has finite volume,
$$
\int_\Omega |v-u|^q \leq |\Omega|^{1-q}\|v-u\|_1^q,
$$
so \(L^1\) convergence implies convergence of the \(q\)-power integrals by the elementary inequality \(\big||v|^q-|u|^q\big|\leq |v-u|^q\).

For a contracted set indicator, the mollified functions take values between zero and one; their superlevel sets converge in measure to the contracted set for each fixed level between zero and one. By coarea, the integral of the perimeters of these level sets tends to the perimeter of the set. Lower semicontinuity gives a lower limit at least that perimeter at every fixed level. In particular, on any closed subinterval of \((0,1)\), Fatou's lemma on its complement bounds the upper limit of the integral over the subinterval by the subinterval length times the perimeter. We can therefore choose regular levels in, for example, \([1/4,3/4]\) with perimeter at most \(P(E_\delta)+o(1)\). Measure convergence is uniform on that interval, and almost every level is regular by Sard's theorem. This gives smooth compactly contained set approximations with convergent volumes and perimeters, followed by \(\delta\downarrow0\).

These two arguments justify the relaxed characterizations claimed above. The same set argument works for \(h_1\). In particular, testing the relaxed functional with indicators yields \(\lambda_{1,q}\leq h_q\), and testing the relaxed set problem with \(\Omega\) yields \(h_q\leq P(\Omega)/|\Omega|^{1/q}\).

The relaxed set infimum is attained. Indeed, bounded convex open \(\Omega\) has finite perimeter, and the whole-space isoperimetric bound gives
$$
\frac{P(E)}{|E|^{1/q}}\ \geq\ c_N |E|^{(N-1)/N-1/q}.
$$
The exponent is negative, so the quotient diverges as the volume goes to zero. (For \(N=1\), a set of finite positive measure and finite perimeter has perimeter at least two, giving the same conclusion.) A minimizing sequence has volumes bounded away from zero, and perimeters bounded because \(|\Omega|<\infty\). Compactness in \(BV\) gives \(L^1\) convergence along a subsequence to an indicator supported in \(\overline\Omega\). The convex boundary has zero \(N\)-dimensional measure, so this is admissible. Lower semicontinuity of perimeter and convergence of volumes give a minimizer.

## 2. Sufficiency of the ordinary self-Cheeger condition

Assume \(h_1(\Omega)=P(\Omega)/|\Omega|\). For any nonnegative relaxed function \(u\), coarea and the ordinary Cheeger inequality for its superlevel sets give
$$
|Du|(\mathbb R^N)\geq h_1(\Omega)\int_\Omega u .
$$
The concavity of \(t\mapsto t^q\) gives, by Jensen's inequality,
$$
\left(\int_\Omega u^q\right)^{1/q}
\leq |\Omega|^{1/q-1}\int_\Omega u .
$$
Consequently
$$
\lambda_{1,q}\geq h_1(\Omega)|\Omega|^{1-1/q}
=\frac{P(\Omega)}{|\Omega|^{1/q}}.
$$
Together with the indicator bounds from Section 1, this proves equality and the asserted value. The strict concavity in Jensen also shows that any nonzero nonnegative relaxed functional minimizer in this case is constant almost everywhere on \(\Omega\).

## 3. Necessity: two perturbations

Now suppose \(\Omega\) is not ordinary self-Cheeger. We show strict inequality for every \(q\in(0,1)\). Two alternatives for the relaxed set infimum require different perturbations.

First suppose \(h_q<P(\Omega)/|\Omega|^{1/q}\). Take an attained relaxed minimizer \(E\). Its complement in \(\Omega\) must have positive measure because a full-measure set in \(\Omega\) has the same whole-space perimeter as \(\Omega\). Use the nonnegative admissible relaxed function
$$
u_\epsilon=\chi_E+\epsilon\chi_{\Omega\setminus E},\qquad 0<\epsilon<1.
$$
Its superlevel sets are nested: they equal \(\Omega\) below height \(\epsilon\) and \(E\) above height \(\epsilon\) up to height one. Coarea therefore gives the exact identities
$$
|Du_\epsilon|=(1-\epsilon)P(E)+\epsilon P(\Omega),\qquad
\int_\Omega u_\epsilon^q=|E|+\epsilon^q|\Omega\setminus E|.
$$
The numerator differs from \(P(E)\) by \(O(\epsilon)\), but, since \(q<1\), the denominator has a positive relative increase of order \(\epsilon^q\). More explicitly, the relative quotient is \(1-c\epsilon^q+o(\epsilon^q)\), where \(c=|\Omega\setminus E|/(q|E|)>0\), because \(\epsilon=o(\epsilon^q)\). For sufficiently small positive \(\epsilon\), its quotient is strictly less than \(h_q\).

In the remaining case \(h_q=P(\Omega)/|\Omega|^{1/q}\), the previous perturbation need not help, because \(\Omega\) itself minimizes the set quotient. Use instead the failure of the ordinary self-Cheeger condition. By definition of \(h_1\), there is a smooth set \(F\Subset\Omega\) of positive measure satisfying
$$
\frac{P(F)}{|F|}<\frac{P(\Omega)}{|\Omega|}.
$$
Take \(v_\epsilon=\chi_\Omega+\epsilon\chi_F\). Again the nested superlevel sets give exact formulas,
$$
|Dv_\epsilon|=P(\Omega)+\epsilon P(F),\qquad
\int_\Omega v_\epsilon^q=|\Omega|+((1+\epsilon)^q-1)|F|.
$$
The derivative at \(\epsilon=0\) of the logarithm of the quotient is
$$
\frac{P(F)}{P(\Omega)}-\frac{|F|}{|\Omega|}<0.
$$
Hence this quotient too is strictly below \(h_q\) for small positive \(\epsilon\).

The relaxed characterization permits both perturbations and preserves their strict inequalities when replaced by smooth tests. The necessity statement follows.

## 4. An explicit convex counterexample

For the open unit square \(Q=(0,1)^2\), clip off four right isosceles triangles of leg \(t\) at the corners, where \(0<t<1/2\). The resulting polygon \(F_t\subseteq Q\), interpreted up to measure zero, has
$$
|F_t|=1-2t^2,\qquad P(F_t)=4-4(2-\sqrt2)t.
$$
For \(0<t<(2-\sqrt2)/2\), this gives \(P(F_t)/|F_t|<4=P(Q)/|Q|\). The relaxation of \(h_1\) shows that \(Q\) is not ordinary self-Cheeger. By the theorem, \(\lambda_{1,q}(Q)<h_q(Q)\) for every \(0<q<1\).

## 5. Unbounded convex domains

Let now \(\Omega\) be unbounded. Take \(B(x_0,r)\subseteq\Omega\) and \(x_i\in\Omega\) tending to infinity, with a subsequence of the directions \((x_i-x_0)/|x_i-x_0|\) converging to a unit vector \(e\). For any fixed \(t\geq0\), convexity supplies the balls
$$
B\!\left(x_0+t\frac{x_i-x_0}{|x_i-x_0|},
(1-t/|x_i-x_0|)r\right)\subseteq\Omega
$$
for sufficiently large \(i\). Passing to the limit with a strictly smaller radius gives \(B(x_0+te,r/2)\subseteq\Omega\). Thus a cylindrical tube with fixed positive radius along a ray lies in \(\Omega\). In dimension \(N\geq2\), long compactly contained cylinders of fixed transverse radius have volumes proportional to their lengths and perimeters bounded by a constant times their lengths. Their corners may be smoothed inside the tube, or one may use smooth prolate ellipsoids with the same orders of volume and perimeter. In dimension one the corresponding tests are long intervals. The ratio defining \(h_q\) is therefore bounded above by a multiple of \(L^{1-1/q}\), tending to zero. By nonnegativity and the general bound \(\lambda_{1,q}\leq h_q\) from approximating smooth compactly contained set indicators, both vanish. The planar vanishing statement already appears in Brasco's treatment of unbounded convex domains; no novelty is claimed for that part.

## Scope, attribution and status

The bounded-domain theorem gives a full equality classification for the proposed range and a counterexample to Remark 1.2. It does not concern the range \(q>1\), for which the equality is already established. The proof uses classical results on whole-space \(BV\), coarea, compactness, and the isoperimetric inequality. Generative AI developed and cross-checked the arguments under Shan Chenxi's research direction. There has been no Lean formalization or external peer review. A bounded literature search did not locate the bounded-convex equality classification or the square counterexample stated in Section 4; this is not an assertion of historical priority.

**Reference.** L. Brasco, [*Beyond Cheeger's constant*, arXiv:2404.03941](https://arxiv.org/abs/2404.03941), Remark 1.2, Lemma 2.2, Example 3.5 and the section on unbounded convex sets. See also the [author's manuscript page](https://cvgmt.sns.it/paper/6511/).

