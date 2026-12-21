# Brémont: joint renewal first passage with heavy waiting times

**Result.** The joint transform of threshold-crossing time and arrival count holds without a finite mean interarrival assumption. The joint stable and slowly varying clock limits apply under their stated regular-variation assumptions. The previously known finite-mean marginal formula is credited.

**Proof outline.** The exponential marks give a retarded first-order equation for the joint transform, with an exact power-series solution. Comparing its normalized coefficients gives stable-clock and slowly varying limits. The marked joint transform goes beyond the previously published finite-mean marginal law.

**Primary source for the problem.** [Reference](https://arxiv.org/abs/2510.21670v2).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks finite product and rational transform identities, not the stochastic recursion or limiting laws.

- [bremont.lean](bremont.lean) and [observed log](bremont.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
