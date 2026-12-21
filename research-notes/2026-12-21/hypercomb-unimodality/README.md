# Galvin–Sharpe: uniform eventual hypercomb unimodality

**Result.** For all sufficiently long spines, there is a single threshold which ensures unimodality for every integer edge size at least 3, including increasing edge sizes. This does not settle all short spines or global log-concavity.

**Proof outline.** For edge size growing at least linearly, compare a finite window of the reversed coefficients with a Poisson sequence and control the tail by defect deletion. For sublinear edge size, the two factorized contributions have nearby means and variances, a common Gaussian limit for their first two finite differences, and monotone shoulders. The Gaussian determinant gives strict central log-concavity. A sequence dichotomy gives the uniform eventual threshold.

**Primary source for the problem.** [Reference](https://academicweb.nd.edu/~dgalvin1/pdf/journal/linear-hyperpaths_J.pdf#page=8).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean verifies the highest-index mode threshold algebra and the factor log-concavity inequalities, not the entire combinatorial count or local limit argument.

- [hypercomb-ratio.lean](hypercomb-ratio.lean) and [observed log](hypercomb-ratio.log)
- [hypercomb-factors.lean](hypercomb-factors.lean) and [observed log](hypercomb-factors.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
