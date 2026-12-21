# Richard: fixed-perimeter staircase polygon column heights

**Result.** At half-perimeter n the column profile scaled by sqrt(n) converges in distribution to sqrt(2) times Brownian excursion. The positive-power column sums have joint limits with mixed moments. The p=1 area case is prior.

**Proof outline.** The two uniform monotone paths decompose into a Dyck separation skeleton and independent flat-step displacement. In each vertical column the two crossing times differ from the normalized horizontal coordinate by a uniform vanishing displacement. The deterministic time change transfers the separation limit to geometric columns. Sub-Gaussian maximal bounds give the mixed moments.

**Primary source for the problem.** [Reference](https://arxiv.org/pdf/math-ph/0605076#page=21).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks the deterministic fiber and horizontal-clock transfer, not the Brownian, concentration or moment limits.

- [staircase.lean](staircase.lean) and [observed log](staircase.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
