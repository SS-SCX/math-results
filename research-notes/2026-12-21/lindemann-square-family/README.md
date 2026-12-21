# Lindemann: closedness and completeness of a square-form family

**Result.** For the specified symmetric-square family, the positive component through (1,0) is closed and geodesically complete precisely when the operator norm is at most 1/2. No algorithmic or wider classification claim.

**Proof outline.** In the allowed range the four roots in x are real for each y, so the component is parametrized by a bounded section of its hyperbolicity cone. Its centroaffine metric is the variance of the four directional roots, and is comparable to the complete Hilbert metric. Above the threshold, an eigenray has a finite point at which the metric ceases to be positive definite.

**Primary source for the problem.** [Reference](https://www.math.uni-hamburg.de/personen/lindemann/dlindemannphd_october_23_2020.pdf#page=173).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks the scalar root factorization, eigenray obstruction and metric comparison, not the projective geometry or completeness theorem.

- [lindemann.lean](lindemann.lean) and [observed log](lindemann.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
