# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs outside direct products

## Original statement

    Does there exist an infinite family of pairwise nonisomorphic finite loopless digraphs satisfying all the conditions below? Equivalently, for every $N\in\mathbb{N}$, does there exist such a digraph $X=(V,\to_X)$ with $|V|>N$?
    
    1. The full automorphism group of $X$ acts transitively on $V$, and its only invariant vertex partitions are the singleton partition and the one-part partition.
    2. The full automorphism group acts transitively on the ordered arcs of $X$.
    3. The adjacency matrix $A_X$ over $\mathbb{C}$ has entry $1$ at $(u,v)$ if $u\to_X v$ and $0$ otherwise. There is no invertible complex matrix $P$ and diagonal complex matrix $D$ satisfying $A_XP=PD$.
    4. For any two finite loopless digraphs $Y,Z$ with at least two vertices each, $X$ is not isomorphic to $Y\times Z$. This direct product has vertex set $V(Y)\times V(Z)$ and its arcs satisfy
    $$
    (y,z)\to_{Y\times Z}(y',z')\quad\Longleftrightarrow\quad y\to_Y y'\ \text{and}\ z\to_Z z'.
    $$

## Source or original work

    Andriaherimanana Sarobidy Razafimahatratra. An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs. Section Four, opening paragraph.

## Definitions and assumptions

    Every digraph is finite and has no loops. Diagonalizability is over the complex numbers.
