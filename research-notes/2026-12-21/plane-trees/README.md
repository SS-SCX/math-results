# Cabello et al.: diameter-three plane trees in a thin slab

**Result.** If the width-normalized slab height of a strictly convex point set is at most 3/10, a noncrossing spanning tree of graph diameter at most three attains at least 102/(5√1381) of the unrestricted Euclidean comparison length. This does not cover arbitrary convex point sets.

**Proof outline.** Mix two extreme stars and two pairs of planar double stars at six rational cutoff points. The per-vertex horizontal attachment bounds dominate a fixed fraction of the corresponding rooted Euclidean comparator; account once for the double-counted common edge. The calculation gives the exact constant at normalized height 3/10.

**Primary source for the problem.** [Reference](https://arxiv.org/abs/2101.00445v2).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks the weighted transfer and exact cutoff constants, not the geometric drawing or planarity.

- [cabello.lean](cabello.lean) and [observed log](cabello.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
