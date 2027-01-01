# Limits of quotients of integer linear recurrences (independent proof)

Research note, 1 January 2027. Shan Chenxi (City University of Hong Kong) directed the research and requested verification; AI reasoning systems principally developed and checked the arguments. Not peer reviewed or Lean-verified.

**Previously solved problem.** This is Problem 5 of Jeffrey Shallit's [Ten Problems I Can't Solve (2000), p. 12](https://cs.uwaterloo.ca/~shallit/Talks/pmc2.pdf#page=12). Shallit's [official updates](https://cs.uwaterloo.ca/~shallit/talks.html) credit Soroosh Yazdani and Sabin Cautis with the solution; this note records an independent argument, not a claim to the original reward or priority.

## Theorem

Let $(a_n)_{n\ge 0}$ and $(b_n)_{n\ge 0}$ be integer-valued sequences satisfying homogeneous constant-coefficient linear recurrences. Suppose $b_n\ne 0$ for infinitely many $n$, and over those indices $a_n/b_n\to A$ for a finite real number $A$. Then $A$ is algebraic over $\mathbb Q$. This includes the original case where the quotient is defined eventually.

## Proof

An integer-valued sequence satisfying a finite linear recurrence over $\mathbb R$ or $\mathbb C$ also satisfies one over $\mathbb Q$. Indeed, the recurrence-coefficient equations have rational entries and right-hand sides. A finite spanning set of their augmented rows gives a finite consistent rational linear system, having a rational solution by Gaussian elimination. It solves all the equations. Thus both ordinary generating functions are rational over $\mathbb Q$.

The pointwise product of two rational linear-recursive sequences is again rational linear-recursive: write them as matrix coefficients of powers of finite rational matrices; the product is a matrix coefficient of the corresponding tensor-product matrix. Consequently

$$
C(z)=\sum_{n\ge0}a_nb_nz^n\in\mathbb Q(z),\qquad
D(z)=\sum_{n\ge0}b_n^2z^n\in\mathbb Q(z).
$$

The radius of convergence $R$ of $D$ is positive because linear recurrence sequences have at most exponential growth. It is finite and at most 1 because infinitely many of the integer coefficients $b_n^2$ are at least 1. By Pringsheim's theorem for nonnegative power-series coefficients, $R$ is a singular point of $D$; since $D$ is rational, it must be a pole. In particular $R$ is algebraic and $D(x)\to+\infty$ as $x\uparrow R$ along real $x\in[0,R)$.

A finite constant $M$ exists with $|a_nb_n|\le M b_n^2$ for every index, since the quotients converge on the nonzero indices and vanish in the product on zero indices. Hence $C$ converges throughout $|z|<R$. For any $\varepsilon>0$, choose $N$ such that $|a_n/b_n-A|<\varepsilon$ for $n\ge N$ with $b_n\ne0$. For real $0<x<R$,

$$
|C(x)-AD(x)|\le\sum_{n<N}|a_nb_n-Ab_n^2|x^n+\varepsilon D(x).
$$

The finite prefix stays bounded as $x\uparrow R$, so dividing by $D(x)$ and taking the upper limit gives

$$
\lim_{x\uparrow R} C(x)/D(x)= A.
$$

But $C/D\in\mathbb Q(z)$, and this rational function has a finite limit at the algebraic point $R$. After cancelling common factors, the denominator is nonzero at $R$. Its value lies in $\mathbb Q(R)$, an algebraic extension of $\mathbb Q$. Thus $A$ is algebraic, as required. $\square$

The proof uses ordinary rational generating functions, positivity of the squared-denominator coefficients, and the classical Pringsheim theorem. The authors of the previous solution are credited above; their proof text was not located and compared here.
