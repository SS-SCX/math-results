# Krasniqi: fixed truncation and high derivative order

**Result.** For every fixed truncation n≥2, the fractional excess of the completely monotone degree tends to zero as m→∞. The argument gives a logarithmic upper bound, not a sharp rate.

**Proof outline.** Use a dyadic common angular return to make the first weighted kernels simultaneously small. A uniform finite-order approximation and the tail of the weights bound the total density at the return. A nearby negative contribution to the Marchaud derivative supplies a rigorous obstruction; the LCM bound controls the return scale.

**Primary source for the problem.** [Reference](https://arxiv.org/abs/2610.33699v1).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks the LCM/Kummer bound and exact margin, not the fractional-density argument.

- [stirling.lean](stirling.lean) and [observed log](stirling.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
