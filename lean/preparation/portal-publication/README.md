# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common length of three directed cycles with exactly seven attachment vertices

## Original statement

    Restrict Question 1.10 to $p=3$ and $s=7$. Call $L\ge 3$ feasible if three vertex-disjoint directed cycles of common length $L$ form a seven-node ornament on some finite difference distance magic oriented base. Prove that $8$ is the least feasible length by giving an attachment at $L=8$ on one such base and proving $L\ge 8$ for every feasible attachment.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Section 1.2, Question 1.10 at $p=3$ and $s=7$.

## Definitions and assumptions

    The base $G$ is a finite oriented simple graph on $n$ vertices with a specified DDM labeling $g$ onto $\{1,\ldots,n\}$. Edgeless bases are allowed. A DDM labeling is bijective onto the consecutive labels and gives every vertex the same weight, which is zero. The weight of a vertex is its incoming neighbors’ label sum minus its outgoing neighbors’ label sum. The three consistently directed cycles are disjoint from the base. Label their $3L$ vertices by one bijection $h$ onto $\{n+1,\ldots,n+3L\}$. For a cycle vertex $x$, its internal weight $w(x)$ is the label of its predecessor minus the label of its successor. In the unshifted weighted sum, each nonzero $|w(x)|$ must occur as a base label. If $w(x)=a>0$, add an arc from $x$ to the base vertex labeled $a$. If $w(x)=-a<0$, add the arc in the reverse direction. Keep the internal arcs and both given label functions. Require the joined graph to be oriented and its combined labeling to be DDM. Exactly seven distinct base vertices must be incident to at least one of the cross arcs.
