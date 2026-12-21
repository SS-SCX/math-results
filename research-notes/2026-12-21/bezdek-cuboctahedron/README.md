# A six-vertex enclosure of cost 10 for the tetrahedral difference body

**Proposition.** If $T$ is a nondegenerate tetrahedron in $\mathbb R^3$, then $\operatorname{vein}(T-T)\leq10$.

This disproves the part of [Bezdek and Litvak's Conjecture 4.2](https://arxiv.org/pdf/1110.4334#page=9) that asserts equality at $12$ for the tetrahedral difference body. It neither proves the conjectured universal upper bound nor determines the exact vertex index of this body.

For a centrally symmetric convex body $K$, write $\|x\|_K=\inf\{t>0:x\in tK\}$. Its vertex index is the infimum of $\sum_i\|p_i\|_K$ over finite sets whose convex hull contains $K$. Invertible linear maps preserve both containment and the gauge costs. An affine map $x\mapsto Ax+b$ of a tetrahedron sends its difference body to $A(T-T)$, so one model suffices.

## The difference body

Take $T$ to have vertices
$
\tfrac12(1,1,1),\quad \tfrac12(1,-1,-1),\quad
\tfrac12(-1,1,-1),\quad \tfrac12(-1,-1,1).
$
The differences of distinct vertices are the twelve vectors obtained by permuting $(\pm1,\pm1,0)$, with independent signs. The difference of two convex combinations is a convex combination of pairwise differences; this follows by taking the products of the two sets of coefficients. The zero difference is already in their convex hull. Hence $T-T$ is their convex hull and equals
$
K=\{x:\|x\|_\infty\leq1,\ \|x\|_1\leq2\}.
$
To see the reverse inclusion, work in each orthant. The nonnegative polytope cut out by $x_i\leq1$ and $\sum x_i\leq2$ has only binary vertices with at most two ones. Any point with two fractional coordinates can be perturbed in opposite directions; a point with just one can be perturbed unless its sum is exactly two, which is impossible with just one fractional coordinate. The zero vector and single-coordinate unit vectors are convex combinations of the stated two-coordinate vertices. This proves the identification. Thus the formula $T-T$ in the conjecture specifies the ordinary cuboctahedron up to linear equivalence, regardless of the historical polyhedron name used in the text.

## The enclosure

Let $J$ be the $3\times3$ all-ones matrix and $Q=(2J-3I)/3$. Since $J^2=3J$, we have $Q^\top=Q$ and $Q^2=I$. Consider the octahedron
$
P=2Q B_1,\qquad B_1=\{x:\|x\|_1\leq1\}.
$
Its six vertices are $\pm2Qe_i$. To show $K\subseteq P$, it is enough to check $\|Qv\|_1\leq2$ at each vertex $v$ of $K$. Coordinate permutations and simultaneous sign reversal commute with $Q$, so there are just two representatives:
$
Q(1,1,0)=(1,1,4)/3,\qquad Q(1,-1,0)=(-1,1,0).
$
Both images have $\ell^1$-norm two. Each vertex of $P$ is, up to permutation and sign, $(-2/3,4/3,4/3)$. The gauge formula
$
\|x\|_K=\max\{\|x\|_\infty,\tfrac12\|x\|_1\}
$
therefore gives $5/3$ at every vertex of $P$. The total cost of the enclosure is $6(5/3)=10$.

## References and scope

Bezdek and Litvak, *On the vertex index of convex bodies*, Advances in Mathematics 215 (2007), 626–641, [DOI: 10.1016/j.aim.2007.04.016](https://doi.org/10.1016/j.aim.2007.04.016), Conjecture 4.2. The [illumination parameter bound for the cuboctahedron](https://cdm.ucalgary.ca/article/download/62108/46729#page=9) of Kiss and de Wet concerns a different quantity. The enclosure above does not assert that the six vertices illuminate the cuboctahedron.

## AI use and verification

Generative AI developed the argument and assisted with drafting. A separate AI reviewer checked the proof. The complete argument is classical. See the verification scope below for the separate Lean component.


## Verification scope and downloadable material

Lean checks the actual enclosing convex hull, the gauge-cost sum and the upper bound on the infimum. It does not separately formalize full dimensionality of the four tetrahedron vertices or affine transfer.

- [bezdek.lean](bezdek.lean) and [observed log](bezdek.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
