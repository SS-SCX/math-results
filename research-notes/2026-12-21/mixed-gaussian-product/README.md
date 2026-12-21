# Lan–Ouimet–Sun: the subunit-total positive power range

**Result.** The inequality of Corollary 2 extends to the remaining 0<s<1 total positive exponent range, using the published singleton moment bound and finite weighted concavity.

**Proof outline.** Apply weighted AM–GM to the single variables raised to power s, integrate against the nonnegative negative-power weight, and apply the published singleton bound to each summand. Pointwise concavity of x↦x^s for 0<s<1 gives the original right-hand side, not an expectation raised to the power after averaging.

**Primary source for the problem.** [Reference](https://arxiv.org/pdf/2505.09976v3#page=5).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean verifies the integration and inequalities under supplied singleton moment bounds, not those Gaussian bounds or Anderson’s theorem.

- [mixed-gaussian.lean](mixed-gaussian.lean) and [observed log](mixed-gaussian.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
