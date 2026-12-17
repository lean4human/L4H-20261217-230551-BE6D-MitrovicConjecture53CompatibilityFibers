# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mitrović’s Conjecture 5.3 on compatibility fibers

## Original statement

    Let $P$ be any finite poset with $n$ elements. For each listing $\omega$, let $\operatorname{Comp}(P,\omega)$ be the set of compositions of $n$ compatible with $\omega$. Let $\mathcal{A}_1,\ldots,\mathcal{A}_k$ be the distinct sets that occur as $\omega$ ranges over all listings of $P$. For each $i$, let $l_i$ be the number of listings $\omega$ with $\operatorname{Comp}(P,\omega)=\mathcal{A}_i$.
    
    Is the number $A(P)$ of order automorphisms of $P$ equal to $\min_{1\le i\le k}l_i$ for every finite poset $P$?

## Source or original work

    Stefan Mitrović, Linear function of a poset, arXiv:2504.20975v1 (2025). Section 5 states Conjecture 5.3 on p. 24. Section 2 defines listings and the composition-to-cut correspondence on p. 2, and defines linear extensions on p. 5. Section 3.1 defines compatibility on pp. 8–9.

## Definitions and assumptions

    A listing is a bijection from the positions to the elements of $P$. A composition of $n$ gives consecutive blocks of the specified positive lengths. It is compatible with a listing if each block is a linear extension of the subposet induced by its entries in their listed order. A composition can be represented by its internal cuts. An order automorphism is a permutation that preserves and reflects the order. The empty poset has one listing and one empty composition, giving one fiber of size one.
