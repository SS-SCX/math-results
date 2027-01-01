# Two properties of the lexicographically least infinite ternary squarefree word

Public research draft, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments, code and computational checking. Not peer-reviewed or formally verified in Lean. No global priority, eligibility or award-payment claim.

## Abstract

Let W be the lexicographically least infinite squarefree word on the ordered alphabet {0,1,2}. We prove that W is not recurrent: its prefix of length 24 occurs exactly once. In addition, W extends one symbol to the left, necessarily by the symbol 2, but does not extend two symbols to the left. We also answer negatively the question whether W contains every finite ternary squarefree word admitting a right-infinite extension. In fact, no single infinite ternary squarefree word has that universality property. The proof combines a classical repetition-threshold theorem and very small exact, reproducible finite certificates.

## 1. Definitions and motivation

A square is a nonempty word repeated twice, of the form uu. A finite or infinite word is squarefree if none of its contiguous factors is a square. A finite word is right-infinite-extendible if it is the prefix of some right-infinite squarefree word. An infinite word is recurrent if every finite factor appears infinitely often. All positions below are indexed from zero.

The lexicographic minimum W exists by compactness of the nonempty set of right-infinite ternary squarefree words. For example, one can construct W successively by choosing at each position the smallest symbol admitting a squarefree infinite continuation.

In Problem 4 of Shallit's 2000 lecture [3], a characterization of this particular word is requested. The later lecture [4] explicitly asks whether every finite right-infinite-extendible word occurs in W. Our results give structural information concerning that characterization and a complete negative answer to the latter question. They make no claim to determine W in closed form or to settle limiting symbol frequencies.

## 2. Certifying infinite extensions

Let D be the infinite fixed point beginning in 0 of the morphism
```
0 -> 0120212012102120210
1 -> 1201020120210201021
2 -> 2012101201021012102 .
```
By Dejean's theorem [1], this word has critical exponent 7/4; the precise morphism and theorem are restated in [2, p. 2]. In particular every factor of D with period q (not necessarily its least period) has length at most 7q/4.

**Lemma 1.** Suppose p is a finite word of length m>0 and j is a nonnegative integer. To prove that pD[j:] is squarefree, it suffices to check the nonexistence of a square starting at i in {0,...,m−1} with period q in {1,...,4m}.

Indeed, a square lying entirely in D[j:] is impossible. A purported square beginning at position i<m with q>4m has a suffix lying in D[j:] of length 2q−(m−i)≥2q−m>7q/4. This suffix retains period q, contradicting Dejean's theorem. All other possible squares are among the stated finite tests. The longest inspected prefix has length at most 9m−1.

We will apply the lemma to two words:
```
p = 010201202101201020120210     (m=24, j=6)
r = 01021201021                  (m=11, j=0).
```
The tests of Lemma 1 have been reproduced independently in Python 3 and standard JavaScript; the Python verifier is included with this manuscript, and the JavaScript verifier is also included. There are 24·96=2304 comparisons in the first test, and 11·44=484 in the second. Both pass. Each verifier generates the needed prefix of D directly by iterating the stated morphism twice on 0. Because its length is 361, it contains all required symbols. No numerical evaluation, probabilistic hashing, or assumption about a finite sample of W is involved.

Thus both p and r admit right-infinite ternary squarefree extensions.

## 3. The initial word and its unique occurrence

**Lemma 2.** The word p above is the length-24 prefix of W.

To see this, any lexicographically smaller finite word of length 24 would first differ at some position i by using a smaller symbol c. Table 1 lists every such pair (i,c) and gives a square suffix represented by its repeated half u. The sole exception is (6,0), giving the seven-letter word 0102010. Every single-symbol extension of that word is impossible: appending 0 gives the suffix 00, appending 1 gives 0101, and appending 2 gives 01020102=(0102)^2. Thus no length-24 squarefree word can start with that exceptional choice either.

Table 1 (indices are zero-based):

| i | smaller c | repeated half u |
|---:|---:|:---|
| 1 | 0 | 0 |
| 3 | 0 | 0 |
| 3 | 1 | 01 |
| 5 | 0 | 0 |
| 6 | 0 | exceptional dead end |
| 6 | 1 | 1 |
| 8 | 0 | 0 |
| 8 | 1 | 201 |
| 9 | 0 | 20 |
| 11 | 0 | 0 |
| 12 | 0 | 10 |
| 12 | 1 | 1 |
| 14 | 0 | 0 |
| 16 | 0 | 0 |
| 16 | 1 | 01 |
| 18 | 0 | 0 |
| 19 | 0 | 2010 |
| 19 | 1 | 1 |
| 21 | 0 | 0 |
| 21 | 1 | 201 |
| 22 | 0 | 20 |

This is a complete finite certificate that p is the lexicographically least squarefree word of length 24. As an independent check the Python verifier performs a lexicographically ordered DFS, visiting only 26 valid words including the empty word before reaching p. Lemma 1 proves that p is extendible to an infinite squarefree word; consequently it is the prefix of W. ∎

**Theorem 1.** The factor p occurs exactly once in W, and W admits no two-symbol left extension.

Neither 0p nor 1p is squarefree, as they begin with 00 and 1010 respectively. Any squarefree two-symbol left extension of p would have to end with 2 before p. The three possible candidates are ruled out explicitly:
```
02p begins 0201 0201;
12p begins 1201020120210 1201020120210;
22p begins 22.
```
So no squarefree word can contain p starting at position at least 2. In W, position 1 is also impossible, because W starts with 0, and p cannot follow 0. By Lemma 2, p does occur at position 0. ∎

In particular W is not recurrent, nor uniformly recurrent. No two-sided infinite squarefree word has W as its right tail. Also, W cannot be a coding of a uniformly recurrent infinite word, for codings preserve uniform recurrence.

**Theorem 2.** More generally, if V is the lexicographically least infinite squarefree word over any finite ordered alphabet and a is its maximal letter, then aV is squarefree.

Suppose that aV contains a square. Since V is squarefree, the square must start at position zero. Write its first half as au and write V=uau v, with u a finite word (possibly empty) and v an infinite word. The suffix u v of V is squarefree. By minimality of V, u v is lexicographically at least u a u v. Cancelling their common initial u gives v≥a u v. Therefore the initial letter of v equals a, since a is the maximal available letter. But then V begins with (u a)^2, contradicting squarefreeness. ∎

It follows from Theorems 1 and 2 that the maximal possible left-extension length of W is exactly one, with the sole symbol being 2.

## 4. The universality question

**Theorem 3.** No right-infinite ternary squarefree word contains every right-infinite-extendible finite ternary squarefree word.

We have already certified that r=01021201021 admits a squarefree right-infinite extension. Directly,
```
0r begins 00;
1r begins 1010;
2r = 201021 201021.
```
Thus r cannot start at a positive position in any squarefree word. Let sigma be the letter permutation 0↦1, 1↦2, 2↦0 and apply it to r and its certified infinite extension. The resulting distinct word sigma(r) is also right-infinite-extendible, and likewise can occur only initially. No right-infinite squarefree word can have both r and sigma(r) at position zero. ∎

For W specifically, r is absent even at its initial position: its first six letters, 010212, differ from the first six of p, 010201. Therefore r is absent altogether. The same is true for each longer prefix of the certified extension rD, giving infinitely many absent right-infinite-extendible words. This answers the explicit universality question in [4] negatively.

## References

[1] F. Dejean, Sur un théorème de Thue, Journal of Combinatorial Theory, Series A 13(1) (1972), 90–99. https://doi.org/10.1016/0097-3165(72)90011-8

[2] E. Vaslet, Critical exponents of words over 3 letters, Electronic Journal of Combinatorics 18 (2011), P125, p. 2. https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p125/pdf/

[3] J. Shallit, Ten Problems I Can't Solve, problem 4, p. 11 (2000). https://cs.uwaterloo.ca/~shallit/Talks/pmc2.pdf#page=11

[4] J. Shallit, Developing Walnut Commands for Sequence Properties, p. 13 (7 November 2024). https://cs.uwaterloo.ca/~shallit/Talks/walnut-properties.pdf#page=13

Original reward and status: [3] offers $25 for a satisfactory characterization with judgment reserved to the author. The current lecture index https://cs.uwaterloo.ca/~shallit/talks.html does not mark this problem solved. Targeted literature searches have not located these exact results, but they do not establish priority. Current eligibility, continued award availability, and whether the present results qualify for payment remain unconfirmed. These results are not represented as a complete characterization or an awarded prize.
