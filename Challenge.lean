module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Written on the Wall II, 392e and 395a — 2-domination for graphs with pairwise edge-disjoint odd cycles

Graph invariants and problem statements adapted from Formal Conjectures.
Copyright 2025–2026 The Formal Conjectures Authors. Licensed under Apache-2.0.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

/-- A simple graph is a **cactus** if no two distinct simple cycles share an edge:
whenever two simple cycles `c₁` and `c₂` share an edge, they traverse the exact same edges. -/
def IsCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (c₁ : G.Walk u u) (c₂ : G.Walk v v),
    c₁.IsCycle → c₂.IsCycle → (∃ e ∈ c₁.edges, e ∈ c₂.edges) →
      ∀ e, e ∈ c₁.edges ↔ e ∈ c₂.edges

/-- Any two odd simple cycles with an edge in common have the same edge set.
No condition is imposed on even cycles. -/
def OddCyclesEdgeDisjoint {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (c₁ : G.Walk u u) (c₂ : G.Walk v v),
    c₁.IsCycle → c₂.IsCycle → Odd c₁.length → Odd c₂.length →
      (∃ e ∈ c₁.edges, e ∈ c₂.edges) → ∀ e, e ∈ c₁.edges ↔ e ∈ c₂.edges

set_option warn.sorry false

open scoped Classical in
/-- For every finite graph with edge-disjoint odd cycles, the matching correction only
needs edges with both endpoints of degree two. Isolated vertices are allowed. -/
theorem OddCyclesEdgeDisjoint.two_domination_degree_two_bound (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.OddCyclesEdgeDisjoint) :
    let L := Finset.univ.filter fun v => G.degree v ≤ 1
    let A₂ := Finset.univ.filter fun v => G.degree v = 2
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑A₂ : Set α)).matchingNumber + L.card := by
  sorry

open scoped Classical in
/-- Prepay any set `S` containing all vertices of degree at most one, and take the first
matching outside it. The second matching needs only endpoints of edges joining two vertices
of degree two. This bound does not require connectedness. -/
theorem OddCyclesEdgeDisjoint.two_domination_prepaid (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.OddCyclesEdgeDisjoint) (S T : Finset α)
    (hS : ∀ v, G.degree v ≤ 1 → v ∈ S)
    (hT : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b = 2 → a ∈ T) :
    (G.kDominationNumber 2 : ℝ) ≤ S.card + (G.induce (↑Sᶜ : Set α)).matchingNumber +
      (G.induce (↑T : Set α)).matchingNumber := by
  sorry

open scoped Classical in
/-- In particular the first matching may omit *all* minimum-degree vertices. -/
theorem OddCyclesEdgeDisjoint.two_domination_delete_min (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.OddCyclesEdgeDisjoint) (hδ : 1 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    (G.kDominationNumber 2 : ℝ) ≤ Ad.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
      (G.induce (↑A2 : Set α)).matchingNumber := by
  sorry

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture392e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

set_option warn.sorry false

open scoped Classical in
/--
Conjecture 392e holds for connected bipartite graphs.
-/
theorem conjecture392e.variants.bipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hbip : G.IsBipartite) (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  sorry

open scoped Classical in
/--
Conjecture 392e holds for trees.
-/
theorem conjecture392e.variants.tree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  sorry

open scoped Classical in
/--
Conjecture 392e holds for connected graphs with at most as many edges as vertices.
-/
theorem conjecture392e.variants.unicyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) (hm : G.edgeFinset.card ≤ Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  sorry

open scoped Classical in
/--
Conjecture 392e holds for connected cacti, including those with odd cycles.
-/
theorem conjecture392e.variants.cactus (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hcactus : G.IsCactus) (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  sorry

open scoped Classical in
/--
Conjecture 392e holds for connected graphs with pairwise edge-disjoint odd cycles.
-/
theorem conjecture392e.variants.odd_cycles_edge_disjoint (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hodd : G.OddCyclesEdgeDisjoint) (hn : 2 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture392e

namespace WrittenOnTheWallII.GraphConjecture395a

open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

set_option warn.sorry false

open scoped Classical in
/-- The 395a matching bound when no edge lies in two distinct odd cycles. -/
theorem conjecture395a.variants.odd_cycles_edge_disjoint (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hodd : G.OddCyclesEdgeDisjoint) (hn : 2 < Fintype.card α) :
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
        (G.induce (↑(N A2) : Set α)).matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture395a
