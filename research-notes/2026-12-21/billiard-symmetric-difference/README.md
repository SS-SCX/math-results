# Exact quarter-chord billiards for symmetric-difference polygon approximation

**Theorem.** Let K be a planar convex body whose boundary γ is a smooth positively curved oval. There is a canonical exact area-preserving positive-twist map germ in an exterior collar. Its short winding-one n-periodic orbits are exactly the corresponding convex polygons whose edges meet γ at their first and third quarter points. For each sufficiently large n, the minimum action of these orbits is the optimal area |K△P| over all convex polygons with at most n vertices (after a stated additive normalization). A smooth global positive-twist extension has Mather β-function satisfying min |K△P| = n β(1/n) for all sufficiently large n. The extension agrees with the natural map near the boundary, and is not claimed geometrically natural away from it. No claim about a natural global map, all small n, rough/flat boundary, perimeter-difference metric, or higher-order terms.

**Sources and context.** P. Albers and S. Tabachnikov, [Monotone twist maps and Dowker-type theorems, final question](https://msp.org/pjm/2024/330-1/pjm-v330-n1-p01-p.pdf#page=24), asks about a β-function or interpolating Hamiltonian for area symmetric difference; S. Tabachnikov [Open problems in billiards and quantitative symplectic geometry, p. 19](https://arxiv.org/pdf/2602.12896#page=19) asks explicitly whether the approximation function is related to a billiard-like system. The rational β convention is Albers–Tabachnikov [arXiv:2307.01485, §2](https://arxiv.org/pdf/2307.01485#page=4). Brass–Lassak, *Problems on approximation by triangles*, [§II](https://refubium.fu-berlin.de/bitstream/handle/fub188/17758/tr_b00-20.pdf#page=2), already record the equal inside/outside side-length condition (the zeroth moment); the first variation below also uses its first moment. Ludwig, [Asymptotic approximation of smooth convex bodies by general polytopes](https://www.dmg.tuwien.ac.at/ludwig/best.pdf), Mathematika 46 (1999), 103–125, Eq. (1.1) already proves the Fejes Tóth leading coefficient (affine perimeter cubed over 32 n²). McClure–Vitale [1975](https://www.dam.brown.edu/people/dem/publications/1975McClureVitaleJMAA.pdf) and Baracco–Bernardi–Nardi [arXiv:2311.01121](https://arxiv.org/abs/2311.01121) concern, in the pertinent statements, inscribed/circumscribed polygons.

## 1. First variation

Write D(P)=A(K)+∫_P(1−2 1_K). Move just one genuine facet line of a convex polygon, keeping the other half-planes fixed, and write the normal velocity on its old facet as an arbitrary affine function of normalized edge position s∈[0,1]. For sufficiently small perturbations all genuine facets persist, because all old edge lengths are positive and vertices have exactly two incident facet lines. Sweeping the moving line gives the derivative proportional to the integral over the old edge of normal velocity times (1−2 1_K). Indeed, corner corrections are O(ε²) since the intersecting lines have positive angles, and dominated convergence inside the straight strip applies since the old line meets ∂K at at most two points. This also justifies summing the derivatives for arbitrary smooth independent facet variations.

If s=a,b are the endpoints of the intersection interval with K, the variations with velocities 1 and s give b−a=1/2 and b²−a²=1/2. No empty/tangent intersection can satisfy the first equality. The unique solution is a=1/4,b=3/4, strictly inside the edge and transverse. Conversely, these two moments vanish for each edge, so all first variations vanish. In particular all vertices are exterior to K.

For a directed stationary edge from p to q whose crossings are A then B, this becomes
p=(3A−B)/2 and q=(3B−A)/2.
The adjacent chord C,D satisfies (3B−A)/2=(3C−D)/2.

## 2. Symplectic collar and exact generator

Use counterclockwise arclength with period L, A=γ(a), B=γ(a+h), 0<h≪1. Denote the extrapolations by P_− and P_+. For independent chord coordinates (a,b), b=a+h, the planar area pullbacks by either extrapolation have the same coefficient −(3/4)det(γ′(a),γ′(b)) in da∧db. It is strictly negative for short positively oriented chords. The same holds in da∧dh.

Use smooth normal coordinates x=γ(s)+rN(s), with N outward. Let (s_±,r_±) be the coordinates of P_±. Taylor expansion gives
```
s_−=a−h/2+O(h²),  s_+=a+3h/2+O(h²);
r_±=3κ(a)h²/8+O(h³).
```
For example P_− differs from γ(a−h/2) by −3h²γ″(a)/8 + O(h³), and analogously P_+ from γ(a+3h/2). For fixed h, a↦s_± is a circle diffeomorphism for uniformly small h, since its derivative is near 1. In these coordinates planar area is −(1+κr) ds∧dr. Together with the pullback determinants, this makes ∂r_±/∂h at fixed s_± strictly positive. Hence each extrapolation is a diffeomorphism onto a band containing a full thin exterior collar; their composition T=P_+∘P_−^(−1) defines the map germ. Also ∂_h s_+ at fixed s_− tends uniformly to 2, using the differentiated first-order Taylor coefficients at h=0, so the map has positive twist in coordinates (s,J) with J=r+κ(s)r²/2. Use a small band; no invariance of any fixed collar is necessary for this statement.

Let η=[x,dx]/2, so dη is area. Direct expansion gives
P_+*η−P_−*η=[B,dB]−[A,dA]=dG,  G(a,b)=2∫_(a)^b γ*η.
On the collar η=J ds+c ds+dχ for a single-valued smooth χ and c=A(K)/L: the difference after subtracting J ds is closed and its period is A(K). When s=s_−, t=s_+ (a valid pair of graph coordinates shrinking the band if necessary), set
S(s,t)=G−c(t−s)−χ(P_+)+χ(P_−).
It has dS=J_+dt−J_−ds, so −S_s=J_−, S_t=J_+, and −S_st>0 for t>s sufficiently close, by the positive twist. S(s,s)=0 and both momenta vanish on the diagonal. It is smooth as a function of (s,t), including at the diagonal: the underlying graph parameter change (a,h)↦(s_−,s_+) has Jacobian approaching 2 and extends smoothly there. The expansion is S(s,s+Δ)=κ(s)Δ³/32+O(Δ⁴), from J_+=3κ(a)h²/8+O(h³), Δ=2h+O(h²), and integrating S_t. This checks the classical leading constant, without claiming a new asymptotic.

## 3. Geometry and exact action

For sufficiently short chords one has the strict lifted order s_−<a<b<s_+. On a periodic orbit making one turn, successive short arcs are therefore disjoint and cyclically ordered. The edge direction of P_+−P_−=2(B−A) is between the tangent directions at a and b. It follows that all edge angles are strictly increasing in a lift, with a total turn of 2π and consecutive differences <π (the latter because adjacent arcs lie within O(h_i+h_{i+1}) of their shared foot). The polygon is strictly convex: relative to any one edge, cross products with the other edges in order are first nonnegative, then nonpositive, with first and last strict signs and total sum zero. Each intermediate cumulative cross product is strictly positive, so all nonincident vertices lie strictly to its left. This also rules out self-crossing. Such a cycle has transverse quarter crossings by construction.

For any such convex polygon P, the exterior half-plane of edge i cuts off the cap of K bounded by the short CCW arc A_i→B_i and chord B_i→A_i. The other selected arcs lie in its closed left half-plane, so the caps have disjoint interiors (using that a cap is the convex hull of its boundary arc). Their union, up to boundaries, is K\\P by the half-plane representation of a convex polygon. The cap area is C_i=∫_(A_i)^(B_i)η−[A_i,B_i]/2. Since [P_−,P_+]=2[A,B], shoelace and this cap formula give
```
|K△P|=A(P)−A(K)+2∑_i C_i=∑_i G_i−A(K)=∑_i S(s_i,s_{i+1}),
```
where the last equality uses the winding-one increment sum L and telescoping χ. This identifies the true unsigned error, not merely a signed approximation.

## 4. Capture of all large-n global minimizers

Dense inscribed polygonal approximations have error tending to zero. If B(0,2r)⊂K, every sufficiently small-error convex P contains B(0,r): a missing point would separate off a cap of B(0,2r) of fixed positive area. Also A(P) bounds r|x| for every x∈P, using the triangle with vertex x and base endpoints ±r perpendicular to x. Thus small-error polygons are uniformly bounded, and for fixed n their sublevel sets are compact (take limits of padded n-vertex lists), giving an optimum. For sequences with error→0, any bounded Hausdorff subsequence has limit K because area of symmetric difference is continuous for these convex bodies and determines them. The boundary convergence follows, e.g., from the inclusions (1−ε/r)K⊂P⊂(1+ε/r)K when support functions are within ε, choosing 0 inside the common disk.

Any optimal polygon with fewer than n genuine vertices would admit a cut at one exterior corner, wholly disjoint from K by the first variation result, adding one side and strictly decreasing the error. Thus optimizers have exactly n vertices. The maximum edge length tends to zero uniformly over all optimizers; otherwise a limiting edge with distinct endpoints and its midpoint would form a nontrivial segment on ∂K, contradicting strict convexity. Its quarter chords are short and oriented forward: the half-plane containing the common disk must be on the interior side of the local cap. It follows that all edges meet the local billiard rule. Normal foot projection of ∂P to ∂K has degree 1, since the normal homotopy avoids the origin, and each edge is short enough that its projected lift is the map's small positive step. Thus the optimum is achieved by one of the winding-one n-periodic orbits. Conversely their actions are actual convex n-gon errors by §3. These facts prove equality of the two minima for all sufficiently large n.

## 5. A global twist extension and its rational β-value

There is no need to suppose the geometric map is naturally defined far outside K. Extend q(s,t)=−S_st(s,t)>0 smoothly to t>s by a cut-off in t−s with a positive constant for all sufficiently large gaps. Keep diagonal L-periodicity and retain q for sufficiently small gaps. Set
```
S̃(s,t)=∫_(v=s)^t ∫_(u=s)^v q(u,v) du dv.
```
This agrees with S near the diagonal, since S(s,s)=S_t(s,s)=0 and −S_st=q there. It defines an exact positive-twist map on (s mod L,J>0): J=−S̃_s=∫_s^t q(s,v)dv increases continuously and strictly from 0 to infinity at fixed s; J′=S̃_t=∫_s^t q(u,t)du likewise increases from 0 to infinity when decreasing s at fixed t. Taking s/L as the normalized angle uses canonical momentum LJ. This supplies a legitimate global twist extension on the open half-cylinder.

For winding-one nondecreasing n-step configurations, minimize ∑S̃ with s_n=s_0+L (s_0 modulo L). The simplex of gaps with sum L and the base-circle factor are compact. Equal gaps give action O(n^(−2)) by the cubic expansion. Any step of a fixed positive size costs uniformly positive action, since S̃>0 for t>s and is diagonally periodic, and each term is nonnegative. Therefore every minimizing configuration has only short steps for sufficiently large n. If a repeated point occurs before a positive step, moving the last repeated point slightly forward changes the action at derivative −J_−<0 (the newly opened first link has derivative zero at zero gap); thus all gaps are positive at a minimizer. Its Euler–Lagrange equations match the successive momenta, giving an actual local winding-one orbit. Conversely any such orbit is among the tested configurations. With the rational definition of β in Albers–Tabachnikov §2 one obtains A(K△P_opt)=n β_{S̃}(1/n) for sufficiently large n, independent of the extension chosen outside the short-gap region. No irrational β or interpolating-Hamiltonian computation is needed for this equality.


## AI use and verification

Generative AI developed the argument and assisted with drafting. A separate AI reviewer checked the proof. The complete argument is classical. See the verification scope below for the separate Lean component.


## Verification scope and downloadable material

Lean checks the quarter-chord identities and Jacobian/action algebra, not existence and geometry of the collar or the optimization result.

- [billiard.lean](billiard.lean) and [observed log](billiard.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
