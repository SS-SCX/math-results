# Nandakumar: extremal ellipse equipartition by nonmeeting chords

**Result.** For nonmeeting full chords, major-axis-parallel equal-area strips maximize the perimeter sum on a noncircular ellipse. For disks, all and only path-dual tilings maximize. Partitions with interior junctions are not compared.

**Proof outline.** For nonmeeting chords the dual graph is a tree. The path maximizes each count of edges whose smaller side contains at least k pieces, and disk chord length increases with that side count. Layer summation gives the disk result. An affine stretch to an ellipse preserves area fractions; equality is possible only in the major-axis direction on a noncircular ellipse.

**Primary source for the problem.** [Reference](https://www.openproblemgarden.org/op/convex_equipartitions_with_extreme_perimeter).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks finite layer/count arithmetic and axial stretch, not the full chord and complete planar geometry.

- [nandakumar.lean](nandakumar.lean) and [observed log](nandakumar.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
