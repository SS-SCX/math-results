# Gómez–Mémoli: exact slices of the six-point sphere problem

**Result.** Determines the full feasible strip 3/2≤b²≤2 and a further sharp conditional gap for 2<b²<5/2 when one matched pair is antipodal. The other configurations and ranges are not resolved.

**Proof outline.** In the central strip, normalized cross-dot constraints force a matched dot product too large for any excluded death scale; the published constructions attain the remaining lower branch. With an antipodal pair, projecting the four other vertices to its equator yields a circle-arc dichotomy, giving the sharp conditional gap.

**Primary source for the problem.** [Reference](https://link.springer.com/article/10.1007/s00454-024-00634-0).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

The Lean sources check the algebraic scalar contradictions, a chart lemma and exact coordinate boundary examples, not the full sphere persistence classification.

- [sphere-central.lean](sphere-central.lean) and [observed log](sphere-central.log)
- [sphere-antipodal.lean](sphere-antipodal.lean) and [observed log](sphere-antipodal.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
