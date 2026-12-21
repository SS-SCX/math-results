# Tian–Wang–Zhao: a smaller sufficient Hardy-space threshold

**Result.** The normalized modulus bound strictly above (17/65)^(1/6) suffices for Hardy-space Toeplitz invertibility. The best universal threshold and the equality case are unknown.

**Proof outline.** Use the published subharmonic/outer-factor route with a different radial profile g. The parameter q=(18/5)g−6 turns both branches of the Schur determinant estimate into positive-coefficient quartics after shifting at g=325/144. The algebra is separate from the Hardy-space invertibility deduction.

**Primary source for the problem.** [Reference](https://arxiv.org/html/2612.26968v1#S5).

This entry is a scope-and-method note, not a complete typeset manuscript.


## Verification scope and downloadable material

Lean checks both scalar polynomial certificate branches, not the subharmonic construction or operator argument.

- [hardy.lean](hardy.lean) and [observed log](hardy.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
