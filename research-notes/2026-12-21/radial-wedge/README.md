# MacPhee–Menshikov–Wade: an explicit radial wedge walk

**Result.** For one explicit uniformly elliptic walk, the logarithmic tail exponent gives the moment threshold, which may lie arbitrarily close to zero. The moment at equality is not determined.

**Proof outline.** For drift cx/(|x|²+4c²+1), the indicial root is √(4c²+(π/(2α))²)−2c. Narrow and wide cosine barriers give opposite stopped hitting estimates; a diffusive survival window in the narrow wedge and a ball-exit bound convert these to the logarithmic tail exponent. The critical endpoint is not decided.

**Primary source for the problem.** [Reference](https://arxiv.org/pdf/0806.4561v2#page=6).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks the four-step law, moment identities and indicial-root algebra, not the stochastic exit-time theorem.

- [wedge.lean](wedge.lean) and [observed log](wedge.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
