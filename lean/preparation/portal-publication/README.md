# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mertens’s conjecture on equal domination growth for grids and cylinders

## Original statement

    Prove that as $m,n\to\infty$ jointly, the per-vertex growth rates of the numbers of dominating sets in the grid and the cylinder converge to the same limit. More precisely, prove that some $\mu\in[1,2]$ has the following property. For every $\varepsilon>0$ there is an integer $N\ge3$ such that for all integers $m,n\ge N$ both inequalities hold.
    
    $$\left|g(m,n)^{1/(mn)}-\mu\right|<\varepsilon\qquad\text{and}\qquad\left|c(m,n)^{1/(mn)}-\mu\right|<\varepsilon.$$
    
    The two dimensions may grow independently, with unrestricted aspect ratio.

## Source or original work

    Stephan Mertens, Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph. Journal of Integer Sequences 27 (2024), Article 24.7.6, Section 5, p. 19, after equation (22). In arXiv:2408.08053v1 the same passage is on p. 20.

## Definitions and assumptions

    Let $m,n$ be integers with $m\ge 3$ and $n\ge 1$. Write $P_k$ for the path on $k$ vertices and $C_k$ for the cycle on $k$ vertices. The grid is $P_m\mathbin{\square}P_n$ and the cylinder is $C_m\mathbin{\square}P_n$, where $\square$ is the Cartesian graph product. A dominating set is a vertex subset $S$ such that every vertex belongs to $S$ or has a neighbor in $S$. Let $g(m,n)$ and $c(m,n)$ be the respective numbers of such subsets, counting each distinct subset of the labelled vertex set once. For each graph this count is its domination polynomial evaluated at $z=1$.
