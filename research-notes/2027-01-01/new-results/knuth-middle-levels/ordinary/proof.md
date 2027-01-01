# A current-word successor for the middle levels, in 2381 ASCII bytes

Public research draft, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments, code and computational checking. Not peer-reviewed or formally verified in Lean. No global priority, eligibility or award-payment claim. This note supersedes the implementation choice in the earlier 2681-byte draft. Both implementations pass a separate, edge-by-edge reconstruction test. They may give different tours.

## Scope and attribution

[Merino, Mička and Mütze, §1.4](https://tmuetze.de/papers/knuth.pdf) offer 2^5 EUR for a simple efficient algorithm in at most 4000 ASCII characters of C++ for either the ordinary middle levels problem or Knuth's stronger problem. [Mütze, survey P24](https://tmuetze.de/papers/survey.pdf) repeats the offer and prefers a successor rule. We address the ordinary problem. These sources do not establish AI eligibility, an unclaimed current award, or acceptance by the authors. Bounded searches for successor rules, implementations and citations cannot certify priority.

The factor, pull operation, six-cycle and nine-vertex disjointness argument are from [Mütze, A book proof of the middle levels theorem](https://arxiv.org/html/2306.13019v4). The earlier Knuth paper already uses centroids, tree potentials and canonical cyclic orderings. The purpose here is a compact local rule. The primary file is successor.cpp in the ordinary directory (2381 bytes). An earlier 2681-byte implementation is not included.

**Theorem.** For every n≥1 the successor on length 2n+1 binary words of weight n or n+1 forms one directed cycle with each edge changing a single bit. The successor needs only the present word. It takes O(n) worst-case time and O(n) space per call in the usual word RAM with word-sized indices. Output of a word also takes O(n) symbol operations. As usual, concrete machines require enough memory and representable lengths, indices, signed heights and intermediate sums.

## Coordinates and directed edges

Write L=2n+1, N=n+1. Encode an ordered rooted tree by a Dyck word x of length 2n, with 1 for descent to a child and 0 for return. Write [x,b,s] for xb rotated right s positions modulo L.

Every permitted word w has unique coordinates. Set b=weight(w)−n and form prefix heights with increments +1 and −1 starting at zero. For b=0, cut just after the first global minimum, allowing the cut after the last letter. Every proper cyclic prefix from this cut has height ≥0, by the minimum property before wrapping and by strict inequality for indices preceding the cut after wrapping (total −1). These same inequalities force the first minimum. The resulting word is x0. For b=1 cut after the last minimum. Every nonempty cyclic prefix then has positive height by strict inequality after the cut and the total +1 on wrapping. These inequalities force the last minimum. The rotated word is 1x. Move the cut one more step to get x1. Thus s is precisely the cut index plus b modulo L as implemented.

If x=1u0v with u,v Dyck and the first displayed 0 closing the initial 1, define R(x)=u1v0. The inverse splits off the last primitive 1v0. Rotation moves to the next corner on the contour of the plane tree, so R^(2n)=id. Define

    f([x,0,s])=[R(x),1,s+1],    f([x,1,s])=[x,0,s].

On the lower level f flips the closing 0 of the first primitive, and on the upper level it flips the final appended bit, with all positions shifted by s. For f inverse the lower level flips the appended bit and the upper level flips the opening 1 of the last primitive. These follow by writing the displayed decompositions before and after the shift. Since f squared on the lower level advances both R and s, the period of R divides 2n and is coprime to L. Each rotation class has exactly one f-cycle, covering both levels and all shifts.

## A local choice without centroid computation

Traverse the plane tree once around its contour. For each directed step i write d_i for the number of vertices on the far side of the edge if it is deleted. A matched descent j and return i give d_j=(i−j+1)/2 and d_i=N−d_j. The array shifts cyclically with the corner. Use the symbols d_i except that 1 is encoded by N. This relabeling is injective since all sizes are between 1 and N−1.

Select the lexicographically least cyclic signature. Ties give identical Dyck words. Indeed, from the unencoded sizes a subtree walk beginning with a descent at j occupies exactly 2d_j letters including its return. Decode the full word by splitting off this first segment, decoding its interior and then the remainder recursively, with empty intervals as base cases. At the start of every nonempty interval in this recursion the next step must be a descent. Thus the signature determines the rooted Dyck word.

A non-star tree has an edge with two non-leaf endpoints (take an internal edge of a path of length at least three). Both sides have at least two vertices. Therefore the minimum side size d>1 is at most N/2. The lex minimum starts with such a side A→B. Every neighbor of B except A is a leaf, since otherwise there would be a strictly smaller side of size >1. There is at least one such neighbor. Consequently the selected rooted word starts 110 and is x=110u0v. Its first primitive ends at zero-based index 2d−1≤n. Conversely no star passes these two tests, since a step to a leaf fails the prefix and a step to its center with n≥2 has size N−1>N/2. For n=1 no prefix 110 is available. Thus the preliminary rejection in chosen() preserves exactly one distinct selected word per non-star.

Pull the first leaf from B to A by changing x to p(x)=101u0v. For the sum of distances over all unordered pairs of vertices, only pairs containing the moved leaf change. Its distances to the N−d vertices on A's side decrease by one and those to the other d−1 vertices on B's side increase by one. The change is 2d−N−1≤−1. Hence each non-star class points to a different class, repeated pulls terminate at the unique star, and the selected edges form a spanning tree, with one outgoing edge from each non-star. This argument covers equal halves as well.

For the original 2681-byte implementation use the same distance calculation for any eligible side. A smallest non-leaf side proves existence. That implementation encodes degree at each corner plus N if ineligible. The next vertex must have degree >1 and the subsequent vertex degree 1, exactly the 110 condition. Modulo N the degrees give a deterministic reconstruction by maintaining the remaining child counts on a stack, initially the root degree and at a new vertex its degree minus one. Descend when a child remains, otherwise return. Thus ties again give one rooted word.

Both files use the two-candidate minimum rotation scan. After k equal symbols and a mismatch, every start displaced by t in [0,k] from the losing start loses to the corresponding displaced winning start, because the same mismatch follows k−t equal symbols. Skip these k+1 losing starts. When pointers coincide, keep one copy. Inductively all starts below the larger pointer except the smaller candidate are excluded. If a pointer exits, the other is minimal. If two starts agree for a full revolution, their positive difference is a cyclic period, so any later start reduces to one below the larger pointer and no smaller rotation is possible. The total lengths of mismatch runs including their last comparison are charged to pointer advances, O(n), with at most one additional full revolution. The final equality check accepts all ties.

## Directed splice and its exact recognition

Write W_i=f^i(x0), Z_i=f^i(p(x)0). Direct substitution gives

    W0=110u0v0  W1=110u1v0  W2=010u1v0  W3=011u1v0
    W4=001u1v0  W5=101u1v0  W6=100u1v0
    Z0=101u0v0  Z1=111u0v0.

The (s,b) pairs for W0 to W6 are (0,0),(1,1),(1,0),(2,1),(2,0),(3,1),(3,0), and for Z0,Z1 they are (0,0),(1,1). Here n≥2 so shifts 0 to 3 are distinct. Within each role f and p are injective. The only possible cross-role collisions would imply x=p(x') directly or after undoing f, impossible by the second bit. Thus the nine-vertex sets over distinct pullable words are disjoint, with nine distinct points in each.

Start from the star and attach child cycles parent first. In the parent cycle replace Z0→Z1 by

    Z0 → W5 → W4 → W3 → W2 → W1 → W6 → f(W6) → ... → W0 → Z1.

The three connecting edges flip one bit by inspection. The reversed four edges and the remaining forward arc partition the child vertices. The parent edge is still directed as required by disjointness, and the child is fresh. Induction gives a directed Hamilton cycle. This order is used only in the proof.

For s=0,b=0 the decoded Dyck word can be x or p(x). Interchange positions 1 and 2 (zero-based) in the 101 case and require chosen(). For other candidate coordinates undo s tree rotations. At (1,1), Z1 would give p(x) and fail the prefix test, as it should. The three explicit word comparisons send W0,Z0,W1 to Z1,W5,W6, respectively. The remaining recognized positions (1,0),(2,1),(2,0),(3,1) use the inverse flip. Uniqueness of coordinates shows there are no false positives. All other vertices follow f. This is exactly the directed splice. At n=1 the selection test always fails.

All scans, the stack construction, and the bounded number of copies and rotations take O(n) time and space per call. Vector growth costs linear total within a call. The main loop stores a start word solely to detect return. No graph, prior vertex, history or initialization table is used by the successor.

## Independent executable check

See the reproduction instructions in the top-level README. The reference.cpp program generates all Dyck words, explicitly rerooting, reparsing each rooted word and comparing all rotations. It builds f by string rotations, then changes directed edges in an explicit table. It reads the standalone executable's output and checks every transition including wraparound, all weights, lengths, counts and absence of repeats. It also checks disjointness of selected neighborhoods and the number of selected pulls. This verifier uses exponential space and is separate from the submitted-size algorithm. Logs cover n=1 through 12 only. The general argument above is independent of those logs.

