# Drivas–Retakh: a smooth high-dimensional obtuse-triangle construction

**Result.** Smoothing a known acute set of 2^(d−1)+1 points gives an infimum upper bound of order 2^(−d). The exact infimum is unknown. Separate asymptotics for the uniform-sphere model and the published ceiling recurrence are not counterexamples to other bounds on the infimum.

**Proof outline.** Start with a finite acute set and add independent small isotropic Gaussian noise to uniformly chosen centers. Distinct labels stay acute in the limit, and exactly two equal labels give one obtuse angle in the limit because the two local first-order signs are opposite. All equal labels reduce to the standard Gaussian model. The two collision probabilities give the stated upper construction; the spherical saddle and the ceiling recurrence are separate computations.

**Primary source for the problem.** [Reference](https://arxiv.org/abs/2508.18414).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks finite label collision counts and an explicit scalar saddle maximum, not asymptotic probability or smoothing.

- [triangle.lean](triangle.lean) and [observed log](triangle.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
