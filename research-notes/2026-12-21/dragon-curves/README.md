# Every finite dragon polygon is simple on the conjectured interval

The certified range is $43/100\le h\le9/20$, where $a=1/2+ih$ and the unfolding angle is $\alpha=\pi-2\arctan(2h)$. The [printed numerical conjecture](https://arxiv.org/pdf/2601.00727#page=30) asks for finite paths at $96.241^\circ\le\alpha<98.195^\circ$; both endpoint comparisons are certified by rational trigonometric bounds in the program. The statement concerns each finite path, not the limiting attractor or the proposed local-gap implication.

Start with the directed segment from 0 to 1. Use $f(z)=az$ and $g(z)=1-\bar a z$; after applying $g$, reverse the traversal. The endpoints of the first-level images agree at $a$ because $f(1)=g(1)$. Reversal changes both the directed edge orientation and the alternating index rule, giving the paper's finite paths, up to a common reflection. The radius-$103/100$ disk about $1/2$ is preserved by both maps: each image has its radius multiplied by $|a|$ and its center moves by $|a|/2$, so $|a|(103/100+1/2)<103/100$ throughout the interval.

To show that the two half paths share only their common endpoint, split them into their four next pairs. Three are strictly separated: $(ff,gf)$, $(ff,gg)$, and $(fg,gf)$. After translating by $a$, the remaining pair $(fg,gg)$ is reduced to multiplication by $T=-|a|^2$ and $U=\bar a^2$. The two resulting initial segments intersect only at zero. For larger stages their $(Tf,Uf)$ pair is the same problem with one fewer stage, after common multiplication by $a$; the other three pairs $(Tf,Ug)$, $(Tg,Uf)$, and $(Tg,Ug)$ are strictly separated. This proves the inductive step for simplicity once the six strict separations are known.

The separation program works uniformly on 40 closed cells for $w=2h$. At a disk leaf it proves a strict squared-distance inequality. At a branching node it proves a strict segment determinant inequality for the initial stage and recursively splits both sides, at the same depth, into four pairs. Thus no initial-stage segment is dropped. Write the two equal-depth affine maps as $z\mapsto(M_Pz+C_P)/2^d$ and $z\mapsto(M_Qz+C_Q)/2^d$. With $J=2(C_P-C_Q)+M_P-M_Q$ and radius $A/B$, the disk sign tested is $B^2|J|^2-16A^2(1+w^2)^d>0$. Each sign on a cell is certified by exact integer Bernstein coefficients.

Run `node certificate.js`. It checks 10,680 decisions, with maximum depth 17, and both angle inclusions. [The archived cell summary](certificate-cells.json) is convenient for checking counts; it is not needed as input. The exact checks were also replayed using an independent coefficient implementation. The separate Lean files check the general certificate bridge and separation arguments, not all of these concrete decisions in the Lean kernel.


## Verification scope and downloadable material

All 10,680 decisions pass independent exact integer replay and Lean’s executable evaluator. Lean kernel proofs are recorded for 220 of 240 root checks, covering 4,960 nodes. In the first cell 0.43 ≤ h < 0.4305, Lean proves the continuous injective traversal at every finite stage without certificate hypotheses; a full-interval kernel result still requires the remaining rows and endpoint checks.

- [dragon-bernstein.lean](dragon-bernstein.lean) and [observed log](dragon-bernstein.log)
- [dragon-separation.lean](dragon-separation.lean) and [observed log](dragon-separation.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.

## Additional Lean verification of the concrete checker

- [Complete executable replay](DragonConcreteEval.lean) and [observed output](DragonConcreteEval.log): the empty failure list checks all 240 root trees and six extra right-endpoint checks. The stage counts are in [this table](DragonConcreteNodeCounts.tsv). This run uses `#eval`: a successful executable check does not itself create a theorem in the kernel.
- [Concrete proof batch](DragonConcreteKernelShort.lean) and [one additional root](DragonConcreteKernel860Root3.lean): `decide +kernel` accepted all roots of indices 0, 1, 2, 4 and 5 for cells 860 through 899, plus index 3 of cell 860. Exactly 201 distinct root proofs cover 2,221 decision nodes. See the [recorded log tail](DragonConcreteKernelShort.log) and [isolated-root log](DragonConcreteKernel860Root3.log). The log tail does not contain every printed declaration.
- [Semantic bridge](DragonConcreteSemantic.lean) and [observed log](DragonConcreteSemantic.log): `DragonConcrete.check_sound` connects the exact integer Boolean checker to the synchronized geometric separator. `DragonConcrete.junction_of_six_checks` checks the actual complex recursive polygon junction under the stated numerical bounds and six successful root hypotheses. This is conditional and is not the unconditional full-interval theorem.

## Later inner-kernel and traversal results

The 201-root batch above remains available as an earlier baseline. [This additional kernel batch](DragonConcreteKernelDeepExtra.lean) and its [observed log](DragonConcreteKernelDeepExtra.log) add root index 3 in cells 861 through 879. Together the two batches cover 220 distinct roots and 4,960 original decisions. That does not make the other 20 root checks, or the right-endpoint executable checks, kernel proofs.

[The exact traversal proof](DragonConcreteTraversal.lean) gives continuity, injectivity, and the recursive polygon as image. The all-stage theorem for the first half-open parameter cell is unconditional relative to the certificate values, which reduce in the kernel. The full closed interval theorem is stated with explicit acceptances of all rows and the right endpoint as premises. [Traversal logs](DragonConcreteTraversal.log) are captured outputs.
