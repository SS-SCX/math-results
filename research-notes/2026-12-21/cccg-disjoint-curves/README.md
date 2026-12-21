# No universal bound on the number of disjoint convex supports

[CCCG 2025, Question 5](https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=4) asks for plane straight-line drawings supported on a bounded number of pairwise disjoint convex curves. The answer is no.

Given a finite selection from each support, choose a compact subarc containing the selected points and take its convex hull. In the nondegenerate case its boundary is contained in the arc and its closing chord. A degenerate hull supplies one containing line. For each pair of nondegenerate hulls that is neither nested nor interior-disjoint, the common boundary has at least two points by the continuous radial functions around a common interior point. Because the arcs are disjoint, each common boundary point belongs to a closing chord. The intersection of a chord with the other convex boundary is at most two points or an interval, so the convex hull of the common boundary has at most four extreme points. Use its supporting lines (or one containing line for a segment). Interior-disjoint hulls use one weak separating line; nested ones need no line.

In an open cell of this arrangement every pair of hull restrictions is nested. Inside their common-boundary hull this is immediate. Outside, take an exposed side of that hull separating the cell from it. The side has common boundary endpoints. On the outer side, the two convex caps have no common boundary. From the midpoint of the side their radial lengths throughout the outward half-circle are positive and continuous if both caps reach that side. Their order cannot change without a common boundary point. This proves nesting there. In all there are at most $L=4\binom{k}{2}+k$ lines.

Use the dual of [Tutte's non-Hamiltonian polyhedral graph](https://doi.org/10.1112/jlms/s1-21.2.98) as a triangular patch, with one triangle as its exterior face. A line cannot meet all 45 open bounded faces: perturbing it off vertices while preserving open hits would give a traversal of every bounded face once and then, using the exterior face, a Hamiltonian cycle in the dual. After $d$ recursive replacements there are $45^d$ open leaf triangles and each line hits at most $44^d$. Take $d$ with $L44^d<45^d$. Insert the recursive patches into all faces of a tetrahedral frame so a bounded framed patch is available regardless of the chosen outside face; uniqueness of the spherical embedding fixes the nested regions.

Inside each leaf place $k+1$ strictly nested triangular cycles using successive octahedral patches. An unhit leaf is wholly inside one open arrangement cell. The three vertices of each cycle are in the largest remaining cap meeting that layer, because the restrictions are totally ordered. The convex hull of those three vertices lies in that cap, so every subsequent layer lies in its interior and is unavailable to that boundary support. Eliminate one support per layer. This is impossible for $k+1$ layers on $k$ supports. The argument uses disjointness and makes no claim for intersecting curves.


## Verification scope and downloadable material

Lean checks the abstract recursive count and the nested-layer obstruction, including convex-interior transfer. The geometric reduction and graph construction are classical arguments, not Lean.

- [cccg-count.lean](cccg-count.lean) and [observed log](cccg-count.log)
- [cccg-layer.lean](cccg-layer.lean) and [observed log](cccg-layer.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
