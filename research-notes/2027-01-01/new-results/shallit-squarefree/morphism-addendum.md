# Addendum: The least infinite ternary squarefree word has no nontrivial morphism fixing it

Public research draft, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments, code and computational checking. Not peer-reviewed or formally verified in Lean. No global priority, eligibility or award-payment claim.
This is an additional structural property, not a complete characterization.

Let W be the lexicographically least right-infinite squarefree word over {0,1,2}. The preceding manuscript proves that its length-24 prefix
    p = 010201202101201020120210
occurs only at position zero in W. Its proof of that prefix combines the classical Dejean 19-uniform 7/4^+-free fixed point with 2304 exact finite exclusions and a complete lexicographic finite certificate.

**Theorem.** The only endomorphism h:{0,1,2}*→{0,1,2}* whose action on W gives h(W)=W is the identity. Both erasing and non-erasing morphisms are included.

**Proof.** Each letter of W occurs infinitely often: otherwise the tail of W would be an infinite squarefree word over at most two letters, impossible since every binary word of length four contains a square.

Suppose h erases one or more letters. If all letters were erased, h(W) would be empty, contrary to h(W)=W. Otherwise, form V by deleting the letters that h erases from W, preserving the order of the remaining letters. This is an infinite word on at most two symbols, and it has a square factor uu with u nonempty. All letters in V have nonempty h-images, so h(u) is nonempty. Hence h(V)=h(W) contains the square h(u)h(u), a contradiction. Thus h is non-erasing.

Assume some letter has image length greater than one, and let a be the first such letter in the order of first appearances of letters in W, namely 0,1,2. The prefix v of W ending at the first a is respectively 0, 01, or 0102. All letters appearing before that first a have one-letter h-images. By comparing the initial segment of h(W) with the identical segment of W, they are fixed pointwise. At the first occurrence of a, the first letter of h(a) must consequently equal a. Since |h(a)|>1 and h is non-erasing, |h^t(a)| grows without bound (at least by one each iteration). In particular h^t(v) is a prefix of h^t(W)=W, and its length eventually exceeds 24.

But all three candidate prefixes v have another occurrence within p at a positive position. (For example, all three occur at position 13.) Since h is non-erasing, applying h^t to that occurrence gives an occurrence of h^t(v) at a positive position in h^t(W)=W. For sufficiently large t that occurrence includes a second occurrence of p. This contradicts the previously proved uniqueness of p. Therefore there can be no letter with h-image of length greater than one.

All images now have length one. As all three letters occur in W, h(W)=W forces each image to equal its source letter. ∎

The theorem rules out any direct nontrivial ternary substitution representation of W, uniform or nonuniform. It does not rule out morphic representations via a larger auxiliary alphabet and a coding, or a finite prefix concatenated to a morphic tail.
