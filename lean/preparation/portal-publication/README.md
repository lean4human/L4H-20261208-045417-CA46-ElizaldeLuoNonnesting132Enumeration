# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde–Luo Problem 1 on enumerating 132-avoiding nonnesting permutations

## Original statement

    For each integer $n\ge 0$, let $c_n(132)$ count words on the multiset $\{1,1,2,2,\ldots,n,n\}$ that avoid the classical patterns $1221$, $2112$, and $132$. The first two exclusions define nonnesting. Avoiding $132$ means that no indices $i<j<k$ satisfy $w_i<w_k<w_j$.
    
    Find an expression for $c_n(132)$. Prove that its ordinary generating function $P(x)=\sum_{n\ge 0}c_n(132)x^n$ satisfies the cubic from Archer and Laudone's theorem:
    
    $$
    x^3P(x)^3-(x^3+3x^2+x)P(x)^2+(2x^2-x+1)P(x)+x-1=0.
    $$
    
    The empty word gives $P(0)=1$. The cubic determines every coefficient since the coefficient of $x^n$ contains the new coefficient $[x^n]P(x)$ with multiplier $1$, and every other term involving $P$ uses lower degrees.

## Source or original work

    Sergi Elizalde and Amya Luo, Pattern avoidance in nonnesting permutations, arXiv:2412.00336v1 (30 November 2024), Section 4, Problem 1, the 132 part. Section 2.1 of v6 (16 January 2026) records the solution.

## Definitions and assumptions

    A classical occurrence is a subsequence with the same strict comparisons and equalities as the pattern. Its positions need only be strictly increasing. Nonnesting forbids arcs $(i,l)$ and $(j,k)$ with $i<j<k<l$. The noncrossing condition forbids arcs $(i,k)$ and $(j,l)$ with $i<j<k<l$. Degree $n$ indexes the number of labels, so the word length is $2n$. The identity is in $\mathbb Z[[x]]$.
