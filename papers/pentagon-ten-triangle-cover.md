# The ten-triangle translation-cover problem: rhombus reformulation and partial optimality

**Shan Chenxi (research coordinator) · 22–23 December 2026; public note 27 December 2026**

The regular-pentagonal instance of the translation-cover problem in Balitskiy–Mitrofanov–Polyanskii, [Triangle covering problems and the Viterbo inequality in the plane](https://arxiv.org/html/2603.12495v2#S6.SS1), §6.1, asks for the smallest area of a convex set that contains translates of ten specified triangles. A natural candidate is the regular pentagonal cover already exhibited there. We prove a reformulation by five rhombi, strict local optimality of that candidate, and exact minimization in the centrally symmetric class. We also show that a triangular cover cannot attain the candidate area and give a restriction on competitive quadrilateral covers. The unrestricted global optimum remains open.

## 1. Normalization and main statements

Let \(\theta=\pi/5\), \(c=\cos\theta\), \(s=\sin\theta\), \(h=\tan\theta/2\), \(a=(1/2,0)\), \(b=(0,h)\), and \(T=\operatorname{conv}\{-a,a,b\}\). For \(k=0,\dots,9\), let \(T_k\) be its rotation by \(k\theta\). Write
\[
R=\operatorname{conv}\{-a,a,-b,b\},\qquad R_k=\operatorname{rot}(k\theta)R,\qquad 0\le k<5.
\]
A cover here is a compact convex body containing a translate of every \(T_k\), with no restriction on overlaps and no further rotations allowed. The candidate \(P\) is a suitably oriented regular pentagon of diagonal length one. Its area is
\[
A_*=\frac{5}{8\sin(2\theta)}\approx0.65716389.
\]

**Results.**

1. A body covers the ten triangles if and only if it contains translates of the five rhombi \(R_0,\dots,R_4\).
2. \(P\) is a strict local area minimizer among covers in the Hausdorff topology, modulo translation.
3. Among centrally symmetric covers the unique minimizer modulo translation is the regular decagon of circumradius \(1/2\), with area \((5/4)\sin\theta\).
4. Every triangular cover has area at least \(3\sqrt3 r^2>A_*\), where \(r=1/(10c\tan(\theta/2))\). A quadrilateral of area at most \(A_*\) must have diagonal imbalance \(\delta\) in the strict range
\[
\sqrt5-2<\delta<\frac{2A_*}{3\sqrt3 r^2}-1.
\]
The imbalance is defined below.

## 2. Exact equivalence to the rhombus cover

If \(K\) contains a translate of each \(R_k\), then it covers the ten triangles by subdivision along the long diagonal. For the converse it is enough to treat \(R=R_0\), since rotating the coordinate frame permutes the input family. Helly's theorem in the plane, applied to the four sets \(K-a,K+a,K-b,K+b\), reduces the task to placing each triple of vertices of \(R\) into \(K\) by translation. The two triples containing both \(a\) and \(-a\) are among the given triangles. We need the triples \((b,-b,a)\) and \((b,-b,-a)\).

Consider ordered triples of points modulo a common translation. The family of such triples that admit a translated placement in \(K\) is convex: for two placements into \(K\), take convex combinations of corresponding points and of their common translations. If an ordered triple \(X=(u,v,w)\) consists of the vertices of any input triangle, the triple obtained by reflecting in the horizontal axis and interchanging the first two entries also admits a translated placement in \(K\). This is because the family of input triangles is invariant under this reflection; no symmetry of \(K\) is required.

Averaging these two triples makes \(u_x=v_x\) and \(w_y=(u_y+v_y)/2\). Modulo common translation, the resulting triple is determined by
\[
d=u_y-v_y,\qquad e=w_x-\frac{u_x+v_x}{2}.
\]
The original \(d,e\) are unchanged by this averaging. The reflected-input argument also supplies the triple with parameters \((d,-e)\): reflect both input triples across the vertical axis before averaging.

For \(T_1\) use \(u=\operatorname{rot}(\theta)b,\ v=-\operatorname{rot}(\theta)a,\ w=\operatorname{rot}(\theta)a\). Directly,
\[
(d,e)=\left(s,\frac c2+\frac1{4c}\right)
=\left(s,\frac{3\sqrt5-1}{8}\right).
\]
For \(T_7\) instead use \(u=-\operatorname{rot}(7\theta)a,\ v=\operatorname{rot}(7\theta)a,\ w=\operatorname{rot}(7\theta)b\), which gives
\[
(d,e)=\left(2sc,s^2\right)
=\left(2sc,\frac{5-\sqrt5}{8}\right).
\]
Let \(\lambda=(3-\sqrt5)/2=(s/c-s)/(2sc-s)\in(0,1)\). For the average of the first triple with weight \(1-\lambda\) and the second with weight \(\lambda\), the parameters are
\[
d=s/c=2h,\qquad e=\frac{9-3\sqrt5}{4}>\frac12.
\]
By taking a further convex combination with the reflected triple of parameters \((d,-e)\), we can attain \(d=2h,\ e=1/2\), and also \(d=2h,\ e=-1/2\). These are precisely the two missing triple configurations. Helly gives a common translation of all four vertices of \(R\) into \(K\), and convexity gives the whole rhombus. Rotating this argument completes the proof.

## 3. The pentagon is a strict local minimizer

Let \(v_0,\dots,v_4\) be the vertices of \(P\) in counterclockwise cyclic order, and \(n_j\) the outward unit normal of the edge \(v_jv_{j+1}\), of length \(L=1/(2c)\). Indices in this section are taken modulo five. Each triangle of three successive vertices is congruent to \(T\). Reflect its middle vertex across the opposite diagonal to obtain a placement of a rhombus, with its other vertices \(v_{i-1},v_{i+1}\). The reflected vertex lies strictly inside \(P\): relative to the center its signed radial coordinate is \(R_P(2\cos(2\theta)-1)\) with \(R_P=1/(2\sin(2\theta))\), and its norm is less than the inradius \(R_P c\). The resulting rhombi are exactly the five orientations, since steps of \(2\theta\) modulo \(\pi\) enumerate all five. Denote the canonically placed rhombus having \(v_i\) as its middle outer vertex by \(Q_i\).

Assume \(Q_i+t_i\subset K\) for translations \(t_i\), with \(t_0=0\) after shifting the entire configuration. Let \(\varepsilon=\max_i|t_i|\). At each \(v_j\) select vectors \(\alpha_j,\beta_j\) from \(\{t_{j-1},t_j,t_{j+1}\}\) that maximize their projections on \(n_{j-1}\) and \(n_j\), respectively. All the points \(v_j+\alpha_j,v_j+\beta_j\) are in \(K\). Define
\[
S(t)=\sum_{j=0}^4\left(\max_{i=j-1,j,j+1} n_{j-1}\cdot t_i+
\max_{i=j-1,j,j+1} n_j\cdot t_i\right).
\]

The closed ten-edge walk visiting \(v_j+\alpha_j\), \(v_j+\beta_j\), \(v_{j+1}+\alpha_{j+1}\) in that cyclic order has signed area
\[
A_*+\tfrac L2 S(t)+O(\varepsilon^2).
\]
Indeed the linear terms from the determinant area formula at \(\alpha_j,\beta_j\) are \(\det(v_{j-1}-v_j,\alpha_j)\) and \(\det(v_j-v_{j+1},\beta_j)\), respectively. These equal \(L n_{j-1}\cdot\alpha_j\) and \(L n_j\cdot\beta_j\), and the quadratic remainders are bounded uniformly.

For clarity, the walk need not itself be simple. Nevertheless its first-order area is a lower bound on the area of \(K\), up to a uniform \(O(\varepsilon^2)\) error. The five long edges perturb the limiting pentagon edges by \(O(\varepsilon)\); incident perturbed long edge lines intersect within \(C_0\varepsilon\) of the corresponding vertex, for a fixed \(C_0\), because their limiting angles are nonparallel. Choose a sufficiently large fixed \(C>C_0+1\), and disjoint disks \(B(v_j,C\varepsilon)\). For small positive \(\varepsilon\), long edges not adjacent to one another are disjoint and avoid nonincident disks. Trim each long edge to the segment exterior to its two incident disks. Join its trim points to the neighboring trim points by a straight segment inside each disk. The resulting simple closed polygon lies in \(K\) by convexity: every trim point is on a segment between points of \(K\). The connecting segments are disjoint from the trimmed long edges except at their endpoints; the two trim points at a vertex are distinct because the incident lines meet only in the interior of the disk. Its orientation is counterclockwise for small \(\varepsilon\), as its signed area tends to \(A_*>0\). Each local replacement changes the signed area by \(O(\varepsilon^2)\), since the old local subwalk plus the reversed new edge is a closed walk of bounded length in edge count contained in \(B(v_j,C\varepsilon)\); the same determinant area formula, centered at \(v_j\), gives the bound. Hence
\[
|K|\ge A_*+\tfrac L2 S(t)-O(\varepsilon^2).
\]

We show that \(S(t)\) has a positive linear lower bound for noncommon normalized translations. Put \(p=c/(c+\cos(2\theta))\in(0,1)\). In the term of \(S\) for \(n_j\) at \(v_j\), bound the maximum from below by the average with weight \(p\) on \(t_{j-1}\) and \((1-p)/2\) on each of \(t_j,t_{j+1}\). In the term for \(n_{j-1}\) use the reflected weights with weight \(p\) on \(t_{j+1}\). The sum of these weighted averages vanishes: the coefficient vector of \(t_i\) is the sum of the two unit normals at angles \(\pm\theta\) to the radial direction of \(v_i\) with weight \(1-p\) each, and the two at \(\pm3\theta\) with weight \(p\) each. These cancel since
\[
(1-p)\cos\theta+p\cos(3\theta)=0.
\]
Thus \(S(t)\ge0\). If equality holds, every maximum equals its weighted average. Because all weights are positive, at each \(j\) the three translations \(t_{j-1},t_j,t_{j+1}\) have equal projections on both \(n_{j-1}\) and \(n_j\). These normals are independent, so the three translations agree. Hence equality holds only for common translations. On the compact normalized set \(t_0=0,\ \max_i|t_i|=1\), continuity gives \(S(t)\ge c_0>0\). By positive homogeneity \(S(t)\ge c_0\varepsilon\) for every normalized configuration. The area estimate is therefore strictly greater than \(A_*\) when \(\varepsilon\) is sufficiently small and positive.

To pass from placement perturbations to the Hausdorff topology, observe that each \(Q_i\) has a unique translate contained in \(P\), namely itself. Its three outer vertices meet the four side normals at angles \(\pm\theta,\pm3\theta\) to the radial direction of \(v_i\). The positive combination of these four normals above is zero, and they span the plane. Any displacement keeping \(Q_i\) in \(P\) has nonpositive projection on all four normals, so all these projections vanish and the displacement is zero. For any sequence of covers \(K_\ell\to P\) in Hausdorff distance, choose translated placements \(Q_i+t_{\ell,i}\subset K_\ell\). The translation vectors are bounded; every subsequential limit gives a placement in \(P\), hence must be zero. Therefore all these translations tend to zero. Normalize by their common first translation and apply the placement estimate. If all translations are equal, \(K_\ell\) contains a translate of \(P\); a proper convex superset of a convex body has strictly larger area. Otherwise normalized \(\varepsilon>0\) and the strict area bound applies. This proves strict local minimality modulo translation.

## 4. Centrally symmetric covers

Let \(K\) be centrally symmetric, with its center translated to the origin. From \(R_k+t\subset K\) we obtain \(R_k-t\subset K\), since each \(R_k=-R_k\). By convexity \(R_k\subset K\). The hull \(D\) of the five centered rhombi is the regular decagon of circumradius \(1/2\): their long-diagonal endpoints are the ten vertices of that decagon, and their short-diagonal endpoints have radius \(h<\tfrac12\cos(\theta/2)\), so lie inside. In particular \(D\subset K\), and \(D\) itself is a cover by Section 2. Its area is \((5/4)\sin\theta\). Equality in the area bound forces \(K=D\), because any proper convex superset has strictly larger area.

## 5. Excluding triangular covers and restricting quadrilaterals

Write \(V(K,R)\) for the planar mixed area, normalized by \(|K+tR|=|K|+2tV(K,R)+t^2|R|\). If a translate of \(R_k\) fits in \(K\), monotonicity and translation invariance of mixed area give \(V(K,R_k)\le |K|\). The mean rhombus (Minkowski average) \(\overline R=\frac15\sum_k R_k\) is a regular decagon. Indeed the rhombus edge length is \(L=1/(2c)\), each of the ten equally spaced directed edge orientations occurs twice among the five rhombi, and the edge vectors in a Minkowski sum merge in their cyclic direction order. Hence the averaged polygon has ten equal sides \(2L/5\), with inradius
\[
r=\frac{1}{10c\tan(\theta/2)}=\frac25\sin(2\theta).
\]
By mixed area linearity, monotonicity, and the disk inclusion, every cover obeys
\[
|K|\ge V(K,\overline R)\ge V(K,r B_2)=\frac r2\operatorname{per}(K),
\]
where \(B_2\) is the unit disk. For a triangle the sharp elementary perimeter-area inequality \(\operatorname{per}(K)^2\ge 12\sqrt3\,|K|\) yields \(|K|\ge3\sqrt3 r^2>A_*\). For the last strict inequality one may use \(\sin(2\theta)>0.95\), \(\sqrt3>1.73\), giving \(3\sqrt3 r^2>0.749\) and \(A_*<0.658\).

Suppose \(K\) is a nondegenerate convex quadrilateral (with four extreme vertices). Let \(\delta\in[0,1)\) be the largest relative imbalance in the two diagonal splits at their intersection. Thus, after an invertible affine transformation, \(K\) has cyclic vertices
\[
(a,0),(0,b),(a-1,0),(0,b-1),\quad 0<a,b<1,\qquad
\delta=\max\{|2a-1|,|2b-1|\}.
\]
For this affine normalization \(|K|=1/2\). The mixed area formula for polygons, using outward normals multiplied by edge lengths, gives
\[
|K-K|=1+2\max\{a(1-b),b(1-a)\}+2\max\{ab,(1-a)(1-b)\}=2+\delta.
\]
For example the four support-function contributions to \(2V(K,-K)\), in cyclic order, alternate between the two maxima in this formula. The final equality follows by writing the sum of these maxima as \(\max(a,b)+\max(0,1-a-b)=\max(a,b,1-a,1-b)\). The area ratio is affine invariant, so \(|K-K|=(4+2\delta)|K|\) in the original coordinates.

The translates of all \(R_k\) in \(K\) imply \(2R_k\subset K-K\); their hull is the regular decagon of circumradius one, of area \(5\sin\theta\). The inclusion is proper: a quadrilateral difference body has at most eight edges (combine cyclic edge directions of \(K\) and \(-K\)). Consequently
\[
|K|>\frac{5\sin\theta}{4+2\delta}.
\]
If \(\delta\le\sqrt5-2\), the right-hand side is at least \(A_*\), using \(8\sin\theta\sin(2\theta)=2\sqrt5\).

For a second restriction choose the diagonal of length \(U\) for which the opposite diagonal is split with imbalance \(\delta\). Let the distances of the two other vertices from the line through this diagonal be \(h_+,h_->0\), labeled with \(h_+\ge h_-\). Their ratio is the same as the ratio of the split opposite-diagonal lengths, by projecting perpendicularly to the first diagonal. Thus \(h_\pm=(1\pm\delta)H/2\), where \(H=h_++h_-\). The area is \(UH/2\). Reflecting each of these opposite vertices across the line joining the first diagonal's endpoints, or applying the triangle inequality to the two side vectors with vertical components chosen positive, gives
\[
\operatorname{per}(K)\ge
\sqrt{U^2+(1+\delta)^2H^2}+\sqrt{U^2+(1-\delta)^2H^2}
>\tfrac32U+\tfrac{\sqrt3}2(1+\delta)H.
\]
Here the first radical dominates its scalar product with \((1/2,\sqrt3/2)\), while the second exceeds \(U\) since \(\delta<1\). Squaring and applying the arithmetic-geometric mean inequality gives \(\operatorname{per}(K)^2>6\sqrt3(1+\delta)|K|\). Combining with the mixed area bound yields \(|K|>(3\sqrt3/2)r^2(1+\delta)\). If \(|K|\le A_*\), both strict inequalities imply exactly the imbalance range stated in Section 1. We do not exclude all quadrilateral covers.

## 6. Context and scope

The regular pentagonal competitor and problem were already described in §6.1 of Balitskiy–Mitrofanov–Polyanskii (arXiv:2603.12495v2, 19 August 2026), in connection with the Haim-Kislev–Ostrover counterexample to the general Viterbo conjecture. This note neither proposes that competitor as new nor asserts global minimization. Its contributions are the five-rhombus equivalence, strict local optimality, symmetric-class solution, and the stated polygonal bounds. A directed search found no earlier report of these exact partial results; this is not a guarantee of historical priority. The unrestricted ten-triangle cover problem remains unresolved by these arguments.

**Attribution and checking.** Generative AI developed and cross-checked the arguments under Shan Chenxi's research direction. This note has not been formalized in Lean or externally peer reviewed.
