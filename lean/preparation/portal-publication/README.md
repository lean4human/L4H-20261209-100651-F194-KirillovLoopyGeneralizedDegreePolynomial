# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kirillov et al.’s Problem 11.3 on the loopy and generalized degree polynomials

## Original statement

    For all finite undirected multigraphs $G,H$, does $L_G=L_H$ imply $GD_G=GD_H$, where $L_G$ is the ordinary loopy polynomial and $GD_G$ is the generalized degree polynomial?

## Source or original work

    Anatol Kirillov, Gleb Nenashev, Boris Shapiro, and Arkady Vaintrob, The Loopy Polynomial: from Tutte’s Universal V-Function to Bizonotopal Geometry, arXiv:2609.07728v1 (7 September 2026). §11.1, p. 63, Problem 11.3 (“Does L_G determine the generalized degree polynomial GD_G?”). The graph conventions are on p. 6, the loopy polynomial is defined in Definition 1.1 on p. 3, and the generalized degree polynomial is defined in Eq. (6.10) on p. 29.

## Definitions and assumptions

    Loops and parallel edges are allowed, and each edge occurrence counts separately. For a non-loop edge $e$, $G/e$ identifies its two endpoints and keeps $e$ as a loop at the merged vertex. $G-e$ deletes only that occurrence of $e$. With $\ell_G(v)$ the number of loops at $v$, the ordinary loopy polynomial is given by
    $$
    L_G=L_{G/e}+tL_{G-e},
    \qquad
    L_G=\prod_{v\in V(G)} x_{\ell_G(v)}\quad\text{if all edges of }G\text{ are loops}.
    $$
    
    For $S\subseteq V(G)$, let $e_G(S)$ count edges with both endpoints in $S$ and $c_G(S)$ count edges with exactly one endpoint in $S$. A loop contributes once to $e_G(S)$ if its vertex is in $S$. Then
    $$
    GD_G(q,r,t)=\sum_{S\subseteq V(G)}q^{|S|}r^{e_G(S)}t^{c_G(S)}.
    $$
