# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nontrivial odd-order Galois groups of domination polynomials

## Original statement

    Does there exist a finite simple graph $G$ such that the splitting field of its domination polynomial $D(G,X)$ over $\mathbb{Q}$ has a Galois group of odd order greater than one?

## Source or original work

    José Luis Cosme-Álvarez and Adrián Zenteno. On the inverse Galois problem for domination polynomials. arXiv preprint, version 1, 2026. Section 5, the first sentence of Question 4, page 15.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite simple graph, possibly disconnected. A subset $S\subseteq V$ is dominating if every vertex in $V\setminus S$ has a neighbor in $S$. The domination polynomial is
    $$
    D(G,X)=\sum_{\substack{S\subseteq V\\ S\text{ dominates }G}} X^{|S|}\in\mathbb{Z}[X].
    $$
    Let $L_G$ be the splitting field over $\mathbb{Q}$ of this entire polynomial. The group in the question is $\operatorname{Gal}(L_G/\mathbb{Q})$.
