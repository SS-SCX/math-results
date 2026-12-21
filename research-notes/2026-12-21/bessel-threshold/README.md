# Yang–Zhang: sharp Bessel quotient phase

**Result.** For μ≥−1/2 and 0<γ<1, the positive quotient with q>−1 increases to 1/(1−γ) for q≥(μ+1/2)(2−γ). Otherwise it has one finite strict global maximum. The concrete value below threshold is not given in closed form.

**Proof outline.** Write W=xI_μ/I_(μ+1), a=μ+1/2 and T as the ratio of the denominator derivative to the numerator derivative. The sign of T′ is controlled by J=(γx+2a−q)W′−γW. Its derivative is (γx+2a−q)W″; its endpoint limits are −γ(2a+1) and a(2−γ)−q. Bessel-ratio convexity and the known quotient asymptotic yield a unique turning point below threshold. The concrete special-function inputs are not Lean lemmas in this bundle.

**Primary source for the problem.** [Reference](https://arxiv.org/abs/2605.20983v3).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks derivatives and turning-point deductions under supplied analytic hypotheses; the concrete Bessel inputs are not formalized.

- [bessel.lean](bessel.lean) and [observed log](bessel.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
