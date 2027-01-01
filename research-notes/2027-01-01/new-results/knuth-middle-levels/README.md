# A compact successor rule for the middle levels and Knuth's cyclic-shift variant

Public research draft, 1 January 2027. Shan Chenxi (City University of Hong Kong) set the research direction and requested independent verification. AI reasoning systems developed the mathematical arguments, code and computational checking. Not peer-reviewed or formally verified in Lean. No global priority, eligibility or award-payment claim.

This is a candidate submission for the single 2^5 EUR (€32) implementation challenge in Merino, Mička and Mütze, *On a combinatorial generation problem of Knuth*, SIAM J. Comput. 51 (2022), §1.4, DOI: 10.1137/20M1377394, and Mütze's updated survey, P24. It does not claim a new proof that a Hamilton cycle exists; the cited articles already established the ordinary and stronger existence theorems. It offers compact implementations satisfying the published 4000 ASCII-character bound.

## Implementations (each a separate standalone program, not summed)

- ordinary/successor.cpp: 2381 ASCII bytes including whitespace/newlines. Given n it lists the middle-level words of length 2n+1, weights n and n+1, cyclically, with each successive word differing in one bit. Successor depends on the present word alone.
- ordinary/star.cpp: 2691 bytes. The same ordinary cycle mapped to the length-2n+2, weight-(n+1) combinations by prefixing n+1−wt(w). Each step including wraparound is a star transposition (swap first bit with a complementary later bit). Current-word successor.
- strong/iso.cpp: 3956 ASCII bytes. ISO C++17 (no GNU-specific headers), star-transposition cycle with 2n+1 equally sized blocks of 2C_n flip indices, each shifted +1 modulo 2n+1 relative to the previous block. O(n²) initialization, O(n) time and memory for every generated combination; successor needs only the current word and fixed n-dependent parameters. Usual word-RAM and integer-representability assumptions apply.

The ordinary proof constructs a directed cycle factor with Dyck coordinates and a spanning tree of leaf-pulls selected through a minimum cyclic signature. Disjoint nine-vertex splices join all cycles. The strong construction joins cycles in the rotation quotient, uses a leaf-completion choice to track orientation, evaluates a signed contour displacement via generating functions, makes it a unit using at most two switches and normalizes it to +1. The detailed proof in the ordinary and strong subdirectories provides the essential combinatorial steps and cites known ingredients. No finite test is used to assert the theorem for all n.

## Reproducibility

Input a positive integer n on standard input. Output is one binary word per line, no repeated starting word.

    g++ -std=c++17 -O3 ordinary/successor.cpp -o successor
    g++ -std=c++17 -O3 ordinary/star.cpp -o star
    g++ -std=c++17 -pedantic-errors -O3 strong/iso.cpp -o iso
    echo 2 | ./iso

For the strong variant, run verifyISO.py in a directory containing the iso executable. Its tests check exact word length/weight, no duplicates, all consecutive star flips including the closing edge, and the +1 block symmetry. The reported complete checks n=1..12 culminate in 10,400,600 distinct words for n=12. A separate root audit recompiled the 3956-byte source with -pedantic-errors and reran this complete verifier with all 12 cases passing. The included ordinary logs and independent verification sources cover n=1..12 for the ordinary implementations. Verification is supplementary to the structural proofs.

For ordinary checks, from ordinary/ run `g++ -O3 -std=c++17 reference.cpp -o reference`, `g++ -O3 -std=c++17 check.cpp -o check`, and build the two corresponding executables. For each n up to 12, pipe `echo n | ./successor | ./reference n` (substitute the integer for n) and `echo n | ./star | ./check n`. For the strong variant, from strong/ run `python3 instrument.py`, build `oracle.cpp` with standard C++17, run the oracle, and run `python3 verifyISO.py` after building iso. The ordinary reference verifier is separate from the size-limited implementation.

## Contribution and status

Shan Chenxi established the research direction and commissioned AI-assisted mathematical research and checking. The candidate algorithms, mathematical arguments, implementations and computational verification were principally developed by AI reasoning agents, with independent AI-assisted checking. No claim is made that the student personally derived or manually verified all mathematics. For the historical implementation challenge, current prize availability, AI-assisted eligibility, and novelty/priority remain for the authors to determine. No award has been confirmed.

Sources:
- https://tmuetze.de/papers/knuth.pdf §1.4
- https://tmuetze.de/papers/survey.pdf P24
- https://arxiv.org/html/2306.13019v4

## Exact source SHA-256

- ordinary/successor.cpp: 559d99a507cabaf9901555668041adb637625ef3e95f1a46f799626a3d5bcebe (2381 bytes)
- ordinary/star.cpp: bb20aacae20fa8d589c5e82319f43c0cfd1b6b24138f315bf9376033e528c857 (2691 bytes)
- strong/iso.cpp: 7a02a093fdeee7c6a5fb1fe48b3e92345dc2b9d746434869c500940d6543f64e (3956 bytes)
