# Nonpolygonality of perimeter maximizers in smooth convex containers

**Shan Chenxi (research coordinator) · 24 December 2026; public note 27 December 2026**

## Abstract

Consider a bounded planar convex container and the problem of maximizing the perimeter of a convex subset of prescribed area. We show that if the container has a regular, strictly convex \(C^2\) boundary and is not a disk, then for every sufficiently large proper prescribed area, none of the maximizers is a polygon. The mechanism is a transfer of area from a low-curvature arc to a high-curvature arc, combined with a second-variation argument on two independently moving vertices. The conclusion refutes the polygonality conjecture proposed by Bogosel in Remark 11 of his 2024 paper, even among smooth strictly convex containers. An elementary circular-arc calculation also yields an explicit strictly convex lens counterexample.

## 1. Problem and context

For a planar convex body \(\Omega\), write \(P(K)\) and \(|K|\) for the perimeter and area of a convex body \(K\). For \(0<A<|\Omega|\), consider

$$
\max\{P(K): K\subseteq\Omega,\ K\text{ convex},\ |K|=A\}.
\tag{1}
$$

In the disk case, Bogosel [1] characterized the solutions as inscribed polygons. Remark 11 in the same paper proposes polygonality for general convex or strictly convex containers. Fattah, Ftouhi and Zuazua [2, Theorem 2 and Section 4.1] established polygonal free boundary and, for the perimeter problem, straight free boundary components; this does not require the entire boundary, including contact portions of the container boundary, to be polygonal. The triangular container case was solved by Ait El Manssour, Fattah and Ftouhi [3].

**Theorem 1.** Let \(\Omega\subset\mathbb R^2\) be a strictly convex body whose boundary is a regular \(C^2\) curve. If \(\Omega\) is not a disk, there is a number \(\delta_0\in(0,|\Omega|)\) such that whenever

$$
|\Omega|-\delta_0<A<|\Omega|,
$$

no maximizer in (1) is a polygon.

Thus the disk is the only container in this smooth strictly convex class for which polygonality holds at all proper area levels. In particular, any ellipse with distinct semiaxes furnishes a smooth counterexample.

## 2. Geometry of inscribed polygons

The admissible family in (1) is nonempty: a homothetic copy of \(\Omega\) centered at an interior point can have the specified area. The Blaschke selection theorem and the continuity of area and perimeter on planar convex bodies for Hausdorff convergence then give existence of a maximizer.

Suppose a maximizing polygon \(Q\) has a list of genuine vertices, with no redundant collinear vertices. If a vertex \(B\) lies in the interior of \(\Omega\), let \(U,V\) be its two neighbors. Move \(B\) a small signed distance parallel to the line \(UV\). The area is unchanged because the height of the triangle \(UBV\) over \(UV\) is unchanged. Both inclusion in the container and the strict convexity of the vertex list persist for sufficiently small moves. The affected part of the perimeter, \(|B-U|+|B-V|\), is strictly convex as a function of the signed distance: both distances are to points on a line at positive perpendicular distance from the moving vertex. At least one arbitrarily small signed move increases the perimeter, a contradiction.

Consequently all vertices lie on \(\partial\Omega\). This is the familiar parallel-chord observation (compare [1, Section 3] and [2, Proposition 13]). For a strictly convex container, distinct points on its boundary, taken in cyclic order, are genuine vertices of their convex hull.

## 3. Short-arc estimates

Take a counterclockwise arclength parametrization \(\gamma\) of \(\partial\Omega\). Write \(T=\gamma'\), let \(N\) be the inward unit normal, and write \(\gamma''=\kappa N\), with continuous nonnegative curvature \(\kappa\). At a point \(\gamma(t)=B\), let \(U=\gamma(t-h)\), \(V=\gamma(t+k)\), where \(h,k>0\).

Uniform continuity of \(\gamma''\) on the compact parameter circle gives

$$
B-U=hT-\frac{\kappa(t)h^2}{2}N+o(h^2),
\qquad
V-B=kT+\frac{\kappa(t)k^2}{2}N+o(k^2).
\tag{2}
$$

The remainders are uniform in \(t\) as \(h,k\) tend to zero, separately in each gap. In particular the estimates below remain valid when \(h/k\) tends to zero or infinity.

### 3.1 Moving a vertex

Keep \(U,V\) fixed as \(B=\gamma(t)\) varies. The associated local perimeter and area contributions, up to constants independent of \(B\), are

$$
p(t)=|\gamma(t)-U|+|\gamma(t)-V|,
\qquad
\alpha(t)=\frac12\det(\gamma(t)-U,V-U).
$$

The area contribution is positive for the counterclockwise ordered inscribed triple. For \(e=(\gamma(t)-U)/|\gamma(t)-U|\) the second derivative of the first distance equals

$$
\frac{(e\cdot N)^2}{|\gamma(t)-U|}+\kappa(t)e\cdot N.
$$

The corresponding unit vector has normal component
\(-\kappa(t)h/2+o(h)\), by (2), and its chord length is \(h(1+o(1))\). The same calculation at \(V\) gives a normal component \(-\kappa(t)k/2+o(k)\). Hence

$$
\begin{aligned}
p''(t)&=-\frac{\kappa(t)^2}{4}(h+k)+o(h+k),\\
\alpha''(t)&=\frac12\det(\kappa(t)N,V-U)
=-\frac{\kappa(t)}{2}(h+k)+o(h+k).
\end{aligned}
\tag{3}
$$

On a closed arc where curvature is bounded below by a positive constant, these estimates imply, uniformly as the span \(h+k\) decreases to zero,

$$
\alpha''(t)<0,\qquad \frac{p''(t)}{\alpha''(t)}=\frac{\kappa(t)}2+o(1).
\tag{4}
$$

### 3.2 Inserting a vertex

Let \(UV\) be an edge joining points on a short positive-curvature arc. Inserting \(B=\gamma(t)\) between them adds an area \(\Delta A\) and perimeter \(\Delta P\). Put \(a=|B-U|\), \(b=|V-B|\), \(d=|V-U|\) and let \(\tau\in(0,\pi)\) be the turning angle between the directed chords \(UB\) and \(BV\). By the cosine law and the triangle area formula,

$$
\frac{\Delta P}{\Delta A}
=\frac{a+b-d}{ab\sin\tau/2}
=\frac{4\tan(\tau/2)}{a+b+d}.
\tag{5}
$$

The two chord directions in (2) make signed angles \(-\kappa(t)h/2+o(h)\) and \(\kappa(t)k/2+o(k)\) with the tangent at \(B\), respectively. Therefore

$$
\tau=\frac{\kappa(t)}2(h+k)+o(h+k),
\qquad
a+b+d=2(h+k)(1+o(1)).
$$

Substituting in (5) yields

$$
\frac{\Delta P}{\Delta A}=\frac{\kappa(t)}2+o(1),
\tag{6}
$$

uniformly in the insertion point as the arc shrinks, including points tending to either endpoint. For each fixed chord, the added area is continuous, is positive at interior insertion points, and tends to zero at an endpoint. Thus arbitrarily small positive prescribed area gains can be realized exactly.

## 4. Proof of Theorem 1

A closed regular strictly convex curve of constant curvature is a circle. Since \(\Omega\) is not a disk, its continuous curvature is not constant. There are two distinct positive curvature values \(\kappa_{\ell}<\kappa_u\): if the minimum curvature is zero, continuity between a zero and a positive value still provides two distinct positive values. Choose a constant

$$
\kappa_{\ell}/2<c<\kappa_u/2.
$$

By (4) and (6), we may choose disjoint sufficiently short arcs \(L,H\) around points with these curvatures, respectively, with the following two strict bounds.

- Every triple in \(L\) satisfies \(\alpha''<0\) and \(p''/\alpha''<c\).
- Inserting a point between two endpoints on \(H\) increases perimeter by more than \(c\) times the added area.

The arcs can be taken with closures in regions of positive curvature. Uniformity of (3) and (6) ensures that the bounds apply to every choice of vertices within these arcs.

Choose six pairwise disjoint open subarcs of \(L\) and two of \(H\), with endpoints inside their respective arcs. The chord through the endpoints of each subarc cuts off a cap of positive area: strict convexity separates the intervening arc from the remainder of the boundary. Let \(\delta_0\) be the minimum of the eight cap areas and \(|\Omega|/2\). If an inscribed polygon of area \(A>|\Omega|-\delta_0\) had no vertex on one of the open subarcs, all its vertices would lie in the complementary closed half-plane and it would miss that cap. Its area would be at most \(|\Omega|-\delta_0\), a contradiction.

Suppose that at such an area there were a polygonal maximizer \(Q\). Section 2 shows it is inscribed, so it has at least six vertices on \(L\) and at least two on \(H\). Select six consecutive vertices on \(L\), grouping them into two disjoint consecutive triples \((U_i,B_i,V_i)\), \(i=1,2\). Their middle vertices \(B_i=\gamma(t_i)\) may be moved independently over sufficiently small open parameter intervals while all other vertices remain fixed. Select also an edge between two consecutive vertices on \(H\), where an additional vertex can be inserted. The contributions affected by these operations are disjoint; the changes in area (by the shoelace formula) and in perimeter add exactly.

Write \(p=p_1(t_1)+p_2(t_2)\) and \(\alpha=\alpha_1(t_1)+\alpha_2(t_2)\) for the variable parts of perimeter and area. At the original parameter \(t^*=(t_1^*,t_2^*)\), each low-arc triple satisfies, for every \(\lambda\ge c\),

$$
(p_i-\lambda\alpha_i)''=\alpha_i''
\left(\frac{p_i''}{\alpha_i''}-\lambda\right)>0.
\tag{7}
$$

It remains to analyze the area constraint on these two variables.

**Case 1: \(\nabla\alpha(t^*)\neq 0\).** The fixed-area constrained maximum implies the first-order relation

$$
\nabla p(t^*)=\lambda\nabla\alpha(t^*)
$$

for some real \(\lambda\). In fact \(\lambda\ge c\). Otherwise, vary a coordinate with nonzero area derivative to decrease the area by \(\delta>0\). The local inverse function theorem allows every sufficiently small positive \(\delta\), and the perimeter changes by \(-\lambda\delta+o(\delta)\). Restoring the area by an insertion on \(H\) gives a perimeter gain greater than \(c\delta\). The combined change is positive for small \(\delta\), contradicting optimality.

Thus (7) implies that the Hessian of \(p-\lambda\alpha\) at \(t^*\) is positive definite, because it is diagonal with positive diagonal entries. The implicit function theorem produces a \(C^2\) curve \(t(s)\) on the level set \(\alpha(t(s))=\alpha(t^*)\) through \(t^*\), with \(t'(0)\ne0\). Since \(\nabla(p-\lambda\alpha)(t^*)=0\), the first derivative of \(p(t(s))\) vanishes at zero, whereas its second derivative is

$$
t'(0)^\top D^2(p-\lambda\alpha)(t^*)\,t'(0)>0.
$$

This is incompatible with a constrained local maximum.

**Case 2: \(\nabla\alpha(t^*)=0\).** Vary one coordinate \(t_i\) by a small signed distance \(s\neq0\), choosing its sign so that

$$
(p_i-c\alpha_i)'(t_i^*)\,s\ge0.
$$

By (7) with \(\lambda=c\), Taylor expansion shows that \(p_i-c\alpha_i\) strictly increases. Likewise \(\alpha_i'(t_i^*)=0\) and \(\alpha_i''(t_i^*)<0\) imply that the area decreases by some \(\delta>0\). Its perimeter change is strictly greater than \(-c\delta\). Again the insertion on \(H\) restores exactly \(\delta\) at a gain greater than \(c\delta\). The total perimeter strictly increases.

Both cases contradict the assumed polygonal maximizer. The cap threshold did not depend on the number of sides of \(Q\), so the argument applies to every polygon at every prescribed area in the stated interval. This proves Theorem 1. \(\square\)

## 5. An explicit strictly convex lens

The smooth theorem is already a counterexample to general polygonality. The same transfer mechanism is especially transparent on circular arcs and also applies without global \(C^2\) regularity.

**Proposition 2.** If a strictly convex planar body has two nontrivial circular boundary arcs of distinct radii, then none of the maximizers in (1) is polygonal for all prescribed areas sufficiently near its full area.

Let the two radii be \(R>r\). Choose small disjoint subarcs of each, with the span of the large-radius subarc less than \(s_0<\pi\) such that \(R\cos^2(s_0/4)>r\). By the cap argument in Section 4, any putative near-full polygonal maximizer (inscribed by Section 2) must have three consecutive vertices on the large-radius arc and two consecutive vertices on the small-radius arc. For a circle of radius \(\rho\), hold the endpoints of a triple fixed, and call the positive angular gaps \(a,b\), with \(s=a+b<\pi\). Set \(y=(a-b)/4\). Direct trigonometry gives the local perimeter

$$
p=4\rho\sin(s/4)\cos y
$$

and the area between the two chords and the endpoint chord

$$
\alpha=\rho^2\sin(s/2)\cos(2y)-\frac{\rho^2}{2}\sin s.
$$

For a change from \(y\) to \(y'\) with different triangle areas, subtraction and the double-angle identities give

$$
\frac{\Delta p}{\Delta\alpha}
=\frac{1}{\rho\cos(s/4)(\cos y+\cos y')}.
\tag{8}
$$

As \(|y|,|y'|\le s/4\), this ratio is between \(1/(2\rho)\) and \(1/(2\rho\cos^2(s/4))\). On the large-radius arc move the middle vertex slightly away from the angular midpoint, reducing area by an arbitrarily small \(\delta>0\) with perimeter loss at most \(\delta/(2R\cos^2(s_0/4))\). On the small-radius arc insert a vertex close to an endpoint of the chord. Formula (8), now with the initial triangle degenerate at that endpoint, shows the perimeter gain is at least \(\delta/(2r)\) when restoring exactly the lost area. The latter exceeds the former by the choice of \(s_0\). This contradicts optimality. \(\square\)

For example, take

$$
\Omega=\overline B((0,0),4)\cap\overline B((4,0),1).
$$

This lens has nonempty interior and is strictly convex (intersections of these closed disks contain every open segment joining distinct points of the intersection in their interior). Its two boundary arcs have radii \(4\) and \(1\); their endpoints are \((31/8,\pm\sqrt{63}/8)\). Proposition 2 applies. This example does not depend on numerical optimization.

## 6. Verification and attribution

The results here are analytic arguments, not computational assertions or claims of formal verification. Generative AI developed and cross-checked the arguments under Shan Chenxi's research direction. The proofs have not been formalized in Lean or externally peer reviewed. A bounded literature check of the original problem and later work disclosed related results for disks, triangular containers and polygonal free boundaries, but did not identify a preceding statement of Theorem 1. No global priority claim is made.

## References

1. B. Bogosel, [A reverse isoperimetric inequality for convex shapes with inclusion constraint](https://doi.org/10.1016/j.jmaa.2024.128636), Journal of Mathematical Analysis and Applications **540** (2024), 128636. See [arXiv:2402.05648, Section 3, Remark 11](https://arxiv.org/html/2402.05648#S3).
2. Z. Fattah, I. Ftouhi and E. Zuazua, [Optimal \(L^p\)-approximation of convex sets by convex subsets](https://doi.org/10.1016/j.na.2025.113866), Nonlinear Analysis **261** (2025), 113866. See [arXiv:2501.00928, Theorem 2 and Section 4.1](https://arxiv.org/html/2501.00928).
3. R. Ait El Manssour, Z. Fattah and I. Ftouhi, [The reverse isoperimetric inequality for convex shapes included in a triangle](https://arxiv.org/abs/2610.36220), arXiv:2610.36220 (26 October 2026).
