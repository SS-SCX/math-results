# A high-density plateau for adaptive napkin seating

**Proposition.** Let V_p(m,n) be the maximum expected number of napkinless diners if n ≤ m diners arrive sequentially at a circular table with m seats, each independently preferring the physical left napkin with probability p. The maître d' chooses a vacant seat using only previous outcomes; a diner takes the other napkin if the preferred one is absent. With fair preferences, for every fixed d∈[15/16,1],
```
lim_(m→∞) V_(1/2)(m,floor(dm))/m = 3/16.
```
The normalization is per seat, not per arriving diner. More generally, for 0<p≤1/2 put μ=2+1/p, d_*(p)=1−p²/μ, and r(p)=(1−p²)/μ. The same argument proves the limit r(p) whenever d≥d_*(p); reflect to use 1−p for p>1/2. This proves a sufficient beginning for the plateau, not that the plateau starts exactly there.

**Primary source.** T. V. Madhavarapu and T. K. Petersen, *The Most Malicious Maître D'*, [arXiv:2407.09000v3](https://arxiv.org/pdf/2407.09000v3), version dated 1 Sep 2026. Their Algorithm B, Proposition 2 and Theorem 1 solve the full circular-table problem, and Corollary 5 gives r(p). Their §6.2 explicitly distinguishes the sparse adaptive model, proposes a strategy for effectively infinite space, and notes that simply interrupting the original B can miss rewards delayed to the end.  

## Exact local scheduling

A separator occupied seat splits the remaining contiguous empty intervals; an untaken napkin touches at most one such interval, so events inside disjoint intervals cannot affect each other. For the probabilistic coupling one can preassign independent preference labels to seats: selection of the next unoccupied seat uses only observed past outcomes, hence its previously unqueried label is still independent and has the correct distribution. This yields the same law as chronological independent diners, and permits filling component intervals in any convenient executable order. Equivalently use fresh independent coins on each arrival and separate independent coin streams for each role of the renewal construction below. A preference on a seat with one or zero napkins can be ignored.

In the source's convention, L_k has an available left boundary napkin and no right boundary napkin, R_k is the reverse, and I_k has neither. Initially seat one diner anywhere. The resulting leaning interval is shunned at its available boundary: the leftmost seat for L_k, rightmost for R_k until the first draw that takes the inward napkin instead of the exterior napkin, producing an I interval. With fair preferences the number has a geometric tail with mean two before truncation (either direction); for general p∈(0,1/2] it is dominated by Geom(p). Any I interval of size ≤3 is processed by Algorithm B exactly and adds at most three active arrivals.

In a main I_k interval with k≥4, seat the pivot k−2 as in Algorithm B. Process its two-seat right-hand component before the remaining left-hand component.
- Pivot takes LEFT, probability p: left-hand I_(k−3) and right-hand L₂. The first L₂ diner sits at its left endpoint, with both napkins available. If this diner takes the physical LEFT napkin (conditional probability p), the surviving right-hand seat has the one internal napkin on its LEFT and is L₁. This seat is harmless and can be postponed until all other active work is complete. If instead the first L₂ diner takes the physical RIGHT (internal) napkin, the last seat is I₁: seat immediately for one reward.
- Pivot takes RIGHT, probability 1−p: left-hand R_(k−3) and right-hand I₂. Process I₂ fully now: one diner takes its only napkin, one is napkinless. In the left-hand R interval, shun from the rightmost end until a diner takes LEFT, which occurs with geometric parameter p, or until it runs out. The first LEFT creates the next I interval. This shunning does not itself score a reward.

The postponed seats are already isolated L₁ components; their only remaining napkin is inaccessible to every other vacant seat. Filling them at the very end only adds zero-reward arrivals and cannot alter any previous outcome. Processing the two components in the stated order instead of the paper's leftmost-gap order preserves the full-seating expected reward. This follows by conditioning after each split on the observed choices and applying the paper's component recurrences to independent remaining labels. Every nonpostponed local seating decision is Algorithm B. Thus completing this reorganized strategy yields the full-seat optimal expectation.

## Coupled renewal and fixed arrival budget

Use independent ideal block variables B_i∼Bernoulli(1−p), C_i∼Bernoulli(p) and G_i∼Geom(p) on {1,2,...}, with all variables independent across and within blocks. B_i=1 means pivot RIGHT, C_i=1 means the first L₂ diner would take LEFT and is only read when B_i=0, G_i is the shunning length read when B_i=1. A complete block has
```
X_i=3+B_i G_i           number of spatial seats processed or reserved,
J_i=(1−B_i) C_i        number postponed to the harmless end,
Y_i=1−J_i              number of napkinless rewards,
X_i−J_i                number of active arrivals.
```
In particular, E X_i=μ, E J_i=p², E Y_i=1−p². For p=1/2 these are 4, 1/4, 3/4; the expected active arrivals per block are 15/4.

Here is an explicit way to localize the infinite blocks on every finite table. Use an independent initial geometric W for the first leaning shun (conditional on the initial branch), so initial inner residual capacity is K_m=max(0,m−1−W); if the leaning table is exhausted there is simply no inner table. Use one common iid block stream thereafter. With S_j=∑_(i≤j)X_i let b_m=max{j:S_j≤K_m}. The finite strategy starts the next block whenever its current inner interval has at least four seats. It does not observe the proposed shunning length in advance: when a block needs a right-leaning shun, it reads preferences one at a time until an inward draw or exhaustion. In the coupling, the blocks whose cumulative lengths fit are therefore executed in full, apart from the small terminal convention below. Any overlong shun is truncated only in the last block, which has J=0. A residual of at most three is handled as a terminal component, which could omit at most one otherwise fitting ideal block (X_i≥3). Hence the actual postponed count D_m differs from ∑_(i≤b_m)J_i by at most one, with O(1) analogous boundary reward error. The initial W is finite almost surely and costs no rewards. The renewal inverse strong law gives b_m/m→1/μ, and the strong law for J_i gives D_m/m→p²/μ. Thus the number T_m=m−D_m of active diners through all possible rewards satisfies T_m/m→d_*(p) almost surely and in L¹. The optimal full reward expectation divided by m tends to E Y_i/μ=r(p), also as in the source.

To serve exactly n=floor(dm), simply follow the same executable algorithm until the nth diner, filling postponed harmless seats only if necessary. Couple this to its full continuation. Relative to full reward, each still-unseated active diner could yield at most one extra unit, while the harmless end yields none. Thus the expected loss is at most E[(T_m−n)_+]. If d≥d_*(p), then E[(T_m−n)_+]/m→0 by bounded convergence, including at equality despite rounding. Conversely any strategy for n diners can be continued to m with arbitrary further seating and can never lose a reward it has already made. Its expected reward is thus bounded above by the full optimum. The two bounds prove the claimed plateau.

**Optional lower bound away from saturation.** On the same stream, stop at the smaller of the two pathwise indices for available spatial capacity and active arrivals: max{j:S_j≤K_m} and max{j:∑_(i≤j)(X_i−J_i)≤n−1−W}. The two indices are correlated, but the concurrent strong laws give their minimum divided by m tending to min(1/μ,d/(μ−p²)). Boundary corrections change at most one completed-block reward, since residual of size ≤3 is handled separately. Rewards collected through these blocks imply liminf V_p(m,floor(dm))/m≥r(p)·min(1,d/d_*(p)); fair-case form min(3/16,d/5). This is only a bound, not optimality below the plateau.

**Last leaning seat convention.** In a one-seat leaning interval, the last diner is forced to take the available outward napkin rather than being physically able to choose inward. The infinite geometric coin at that last position is therefore fictitious. If it indicates inward, the predicted new I interval would have size zero, exactly the actual exhaustion state; if not, it predicts an overlong block, which is truncated. Either way the number of consumed seats and the rewards are correctly coupled, and the bounded terminal correction is unchanged.

## AI use and verification

Generative AI developed the argument and assisted with drafting. A separate AI reviewer checked the proof. The complete argument is classical. See the verification scope below for the separate Lean component.


## Verification scope and downloadable material

Lean checks the block/geometric means, numerical threshold and deterministic budget squeeze; not the stochastic seating or optimality theorem.

- [napkin.lean](napkin.lean) and [observed log](napkin.log)

Toolchain of the observed Lean replay: Lean 4.19.0; Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archived logs are not assertions of a new replay during this Git commit.

The proof arguments, code, and drafting in this collection were developed with generative AI. Independent AI reviewers and, where stated, exact replays checked the recorded claims. This is a research archive, not peer review or a claim of publication priority.
