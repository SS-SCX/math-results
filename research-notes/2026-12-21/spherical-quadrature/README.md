# Marzo: negative mass for random spherical quadrature

**Result.** At the exact interpolation count, iid uniform nodes and the harmonic projection determinantal ensemble give a dimension-dependent positive lower bound on total negative mass, with exponentially high probability. No claim for arbitrary ensembles or oversampling.

**Proof outline.** A positive fraction of disjoint wavelength-scale caps are empty with high probability. Sum localized polynomial witnesses for the empty caps; the sum is uniformly bounded and nonpositive on all sample nodes but has positive integral. Exact quadrature must then put a constant amount of weight below zero. The harmonic ensemble uses a uniform cap concentration gap and negative dependence.

**Primary source for the problem.** [Reference](https://arxiv.org/html/2504.04845v1#S6).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks finite signed-weight duality and norm implications; it does not verify the spherical or random-process steps.

- [marzo.lean](marzo.lean) and [observed log](marzo.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
