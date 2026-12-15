# Two matching bounds for 2-domination in graphs with edge-disjoint odd cycles

A set $D$ **2-dominates** a finite simple graph $G$ if every vertex outside $D$ has at least two
distinct neighbours in $D$. Write $\gamma_2(G)$ for the smallest size of such a set and $\mu(G)$
for the maximum size of a matching.

We prove the bounds of *Written on the Wall II* **392e and 395a** for connected graphs on more than
two vertices in which **distinct odd cycles share no edge**. Cycles are distinguished by their edge
sets. Even cycles may overlap. The class includes all bipartite graphs and all cacti. Both
unrestricted inequalities have counterexamples.

## A common bound

Let $A_d$ be the vertices of degree $d$, let $\delta$ be the minimum degree and put
$L=A_0\cup A_1$. Write $G-S=G[V\setminus S]$. The open neighbourhood $N(B)$ is the union of the
neighbourhoods of vertices in $B$, so it can meet $B$.

Suppose $G$ satisfies the odd-cycle condition. Choose any $S$ containing $L$ and any $T$ containing
both ends of every edge of $G[A_2]$. Then

$$
\gamma_2(G)\le |S|+\mu(G-S)+\mu(G[T]). \tag{1}
$$

This holds even for disconnected graphs with isolated vertices. We can take $T=A_2$ or $T=N(A_2)$.
Every edge of $G[A_2]$ also belongs to $G[N(A_2)]$, so choosing $A_2$ gives at least as strong a
bound.

If $G$ is connected and has more than two vertices, then $L\subseteq A_\delta$. Set $S=A_\delta$
and $T=N(A_2)$. Enlarging the first matching domain gives

$$
\gamma_2(G)\le \mu(G)+\mu(G[N(A_2)])+|A_\delta|. \tag{392e}
$$

Alternatively, let $M$ be the degree class of maximum size, breaking ties in favour of the smallest
degree. Keeping the first matching outside $A_\delta$ and using $|A_\delta|\le |M|$ gives

$$
\gamma_2(G)\le |M|+\mu(G-A_\delta)+\mu(G[N(A_2)]). \tag{395a}
$$

## Nine theorems

The first three results assume `SimpleGraph.OddCyclesEdgeDisjoint`. The six WOWII variants below
concern connected graphs of order greater than two. The special cases overlap. Links lead to the
proofs in [Solution.lean](Solution.lean), with full declaration names in
[comparator.json](comparator.json).

| Declaration (abbreviated) | Hypotheses and conclusion |
| --- | --- |
| [`two_domination_prepaid`](Solution.lean#L1219) | Inequality (1) for every admissible $S,T$ |
| [`two_domination_degree_two_bound`](Solution.lean#L1273) | $\gamma_2(G)\le\mu(G)+\mu(G[A_2])+\lvert L\rvert$ |
| [`two_domination_delete_min`](Solution.lean#L1257) | If $\delta\ge1$, inequality (1) with $S=A_\delta$ and $T=A_2$ |
| [`conjecture392e.variants.odd_cycles_edge_disjoint`](Solution.lean#L1460) | 392e for graphs with edge-disjoint odd cycles |
| [`conjecture395a.variants.odd_cycles_edge_disjoint`](Solution.lean#L1483) | 395a for the same class |
| [`conjecture392e.variants.bipartite`](Solution.lean#L1398) | 392e for bipartite graphs |
| [`conjecture392e.variants.tree`](Solution.lean#L1416) | 392e for trees |
| [`conjecture392e.variants.unicyclic`](Solution.lean#L1429) | 392e when $\lvert E\rvert\le\lvert V\rvert$, including trees |
| [`conjecture392e.variants.cactus`](Solution.lean#L1442) | 392e when distinct cycles of any parity share no edge |

## Proof of (1)

1. **Break the odd cycles.** On each odd cycle, label vertices by whether their degree in $G$ is
   two or at least three. The labels cannot alternate all the way around. Delete one edge whose
   ends have the same label. The remaining graph $H$ has no odd cycle and is bipartite.
2. **Cover the edges outside $S$.** Take a minimum vertex cover $C$ of $H-S$. By
   [Kőnig’s theorem](https://arxiv.org/abs/2009.03780), its size is $\mu(H-S)\le\mu(G-S)$. The
   [Lean argument](Solution.lean#L348) derives the needed inequality from
   [Hall’s theorem](https://doi.org/10.1112/jlms/s1-10.37.26). On each side of the bipartition a
   subset of the cover must have at least as many neighbours outside the cover, or replacing it by
   those neighbours would shrink the cover. Hall gives two disjoint matchings saturating the two
   parts of $C$.
3. **Repair the degree-two pairs.** Each deleted edge incident to a vertex of degree $d\ge3$ comes
   from a different odd cycle using two incident edges there. At most $\lfloor d/2\rfloor$ edges
   are lost, leaving at least two. A vertex of degree two lies on at most one odd cycle, so all
   deleted edges joining two such vertices form a matching in $G[T]$. Select one end of each of
   these edges.

Together, $S$, $C$ and the selected endpoints 2-dominate $G$. Every unselected vertex has all its
surviving neighbours in the cover $S\cup C$. If it lost an edge and had degree two, the other end
of the lost edge was selected as well. This proves (1).

## Sharpness and scope

The following examples are informal.

**Equality beyond bipartite graphs and cacti.** Start with $K_{2,3}$ on parts $\{u,v\}$ and
$\{x,y,z\}$. Glue a triangle $xab$ at $x$, which had degree two and now has degree four. The
four-cycles $uxvyu$ and $uxvzu$ share edges, while $xab$ is the only odd cycle. Thus the graph lies
in neither of the two special families.

The edges $uy,vz,ab$ give $\mu(G)=3$ by order. The only edge on $A_2=\{y,z,a,b\}$ is $ab$, whereas
$N(A_2)=\{u,v,x,a,b\}$ admits the matching $ux,ab$. Hence $\mu(G[A_2])=1<2=\mu(G[N(A_2)])$. Any
2-dominating set contains at least two of $x,a,b$. It also contains both $y,z$ or, if either is
omitted, both $u,v$. The set $\{u,v,a,b\}$ works. Thus $\gamma_2(G)=4=3+1$ attains (1) with
$S=\varnothing$ and $T=A_2$.

**The second matching term in 392e is necessary.** Join a hub by one edge to each of $t\ge2$
disjoint triangles and attach a single leaf to the hub. In this cactus $A_\delta$ consists of the
leaf and $N(A_2)$ is exactly the union of the triangles. Thus $\mu(G[N(A_2)])=t$ and $\mu(G)=t+1$,
since at most one matching edge meets the hub. Any 2-dominating set contains the leaf and at least
two vertices per triangle. Choosing the leaf, each attachment vertex and one more vertex in each
triangle suffices. Consequently $\gamma_2(G)=2t+1$. With the other coefficients fixed at one, the
coefficient of the second matching must be at least $(t-1)/t$ for every $t$, hence at least one.

**The cycle condition is sufficient but unnecessary.** In $K_4$ triangles share edges, yet
$\gamma_2=\mu=2$ and both inequalities hold. The open
[Formal Conjectures PR #10155](https://github.com/google-deepmind/formal-conjectures/pull/10155)
treats $\delta\ge3$. The two hypotheses are incomparable. $K_4$ satisfies only the degree
hypothesis and the seven-vertex graph satisfies only the cycle hypothesis.

## Context and counterexamples

As of 15 December 2026, the
[UHD WOWII register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
lists
[392e and 395a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)
as open with counterexamples pending review. Its
[comments](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json)
record counterexamples submitted by Yuval Dobzinski on 28 November. We do not identify those
submissions with any of the following constructions.

- [Ronak Patel, v1.0.0](https://github.com/ronak14p/wowii-392e-lean/releases/tag/v1.0.0) gives a
  family with unbounded violations of 392e and 392f. The 67-vertex Lean example contains the
  overlapping odd cycles $1,5,0,4,7,i,6,1$ for $i=2,3$ in each branch.
- [Derek Blair, math-proofs #58](https://github.com/derekblair/math-proofs/pull/58) gives a
  [15-vertex counterexample to 395a](https://github.com/derekblair/math-proofs/blob/dd49bbba2030c155bd85ee289a97ef6cffb68b81/research/graph-conjecture-results-2026-11-25/wowii/WOWII395a.lean).
  Its cycles $0,10,14,3,13,i,11,0$ for $i=1,2$ share edges.
- `lukeivers/wowii-lean4-proofs` at `eeaddd23` gives
  [392e on 20 vertices](https://github.com/lukeivers/wowii-lean4-proofs/blob/eeaddd23946255f084003a4c262abcea69e191e3/WowiiProofs/WOWII392e.lean)
  and
  [395a on 15](https://github.com/lukeivers/wowii-lean4-proofs/blob/eeaddd23946255f084003a4c262abcea69e191e3/WowiiProofs/WOWII395a.lean).
  In both `blockAdj` definitions the 7-cycles $0,1,3,5,7,4,2,0$ and $0,1,3,6,7,4,2,0$ share the
  edge $0$–$1$. Add 2 or 11 to the local labels in 392e and 6 in 395a.

[DeLaViña et al. (2011), Theorem 3](https://doi.org/10.1016/j.aml.2011.01.013) gives
$\gamma_2\le\mu$ at minimum degree at least three.
[Chellali (2006), Theorems 5 and 8](https://doi.org/10.7494/opmath.2006.26.1.5) gives lower bounds
on cacti and graphs with at most one cycle. Related upper bounds have different correction terms.
[Correia on 392b](https://doi.org/10.5281/zenodo.24844859) counts vertices with exactly one
degree-two neighbour. [He on 392d](https://doi.org/10.5281/zenodo.24670164) uses a second matching
outside $N(N(P))$, where $P$ is the set of leaves.

## Verification

Use Lean 4.36.0 and the [pinned Mathlib dependencies](lake-manifest.json). On Linux with Python 3
and Bubblewrap, run

```sh
lake exe cache get
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker Solution
scripts/verify-comparator.sh
```

[Challenge.lean](Challenge.lean) contains nine statement placeholders.
[Solution.lean](Solution.lean) imports Mathlib independently. The audit checks every solution
declaration, including private and generated ones, allowing only `propext`, `Classical.choice` and
`Quot.sound`. The script runs Comparator with Lean’s default kernel, con-ron and nanoda.

The two conjecture statements, the domination and matching definitions, and the lemmas
`kDominationNumber_le_of_isKDominating` and `matching_card_bound` are adapted from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8)
under [Apache-2.0](LICENSE). [formalization.yaml](formalization.yaml) records the sources and
verification scope.
