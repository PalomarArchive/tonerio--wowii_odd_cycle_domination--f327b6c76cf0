module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hall
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-!
# Written on the Wall II, 392e and 395a — pairwise edge-disjoint odd cycles

We first select a set containing all vertices of degree at most one.
We then bound the cost of a bipartite vertex cover by a matching outside
that set. A second matching accounts for the deleted edges that join
vertices of degree two. Only the odd cycles need to be edge-disjoint.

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

omit [Fintype α] [DecidableEq α] in
/-- A `k`-dominating set bounds the `k`-domination number. -/
lemma kDominationNumber_le_of_isKDominating (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    {D : Finset α} (hD : G.IsKDominating k D) : G.kDominationNumber k ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- In a finite graph, twice the number of edges of any matching is at most the number of
vertices: each edge contributes two distinct vertices, and a matching's edges are vertex-disjoint. -/
theorem matching_card_bound (G : SimpleGraph α) (M : Subgraph G) [Fintype ↥M.edgeSet]
    (h : M.IsMatching) : 2 * M.edgeSet.toFinset.card ≤ Fintype.card α := by
  have hdisj : ∀ e ∈ M.edgeSet.toFinset, ∀ f ∈ M.edgeSet.toFinset, e ≠ f →
      Disjoint e.toFinset f.toFinset := by
    intro e he f hf hef
    rw [Set.mem_toFinset] at he hf
    rw [Finset.disjoint_left]; intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    rw [Subgraph.mem_edgeSet] at he hf
    apply hef; rw [h.eq_of_adj_left he hf]
  have hcard2 : ∀ e ∈ M.edgeSet.toFinset, e.toFinset.card = 2 := by
    intro e he; rw [Set.mem_toFinset] at he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset he))
  calc 2 * M.edgeSet.toFinset.card
      = ∑ e ∈ M.edgeSet.toFinset, e.toFinset.card := by
        rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]; omega
    _ = (M.edgeSet.toFinset.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card α := by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)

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

lemma IsCactus.oddCyclesEdgeDisjoint {V : Type*} {G : SimpleGraph V} (h : G.IsCactus) :
    G.OddCyclesEdgeDisjoint :=
  fun _ _ c₁ c₂ hc₁ hc₂ _ _ => h c₁ c₂ hc₁ hc₂

/-- Every acyclic graph (and in particular every tree) is a cactus. -/
lemma IsAcyclic.isCactus {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) : G.IsCactus :=
  fun _ _ c₁ _ hc₁ => (h c₁ hc₁).elim

/-- Every tree is a cactus. -/
lemma IsTree.isCactus {V : Type*} {G : SimpleGraph V} (h : G.IsTree) : G.IsCactus :=
  h.isAcyclic.isCactus

private lemma cycle_edges_of_deleteEdges_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {x y : V} (hadj_xy : G.Adj x y)
    (c' : G.Walk x x) (hc' : c'.IsCycle) (hec' : s(x, y) ∈ c'.edges) :
    ∃ p : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Walk x y,
      p.IsPath ∧ ∀ f, f ∈ c'.edges ↔ f = s(x, y) ∨ f ∈ p.edges := by
  let S : Set (Sym2 V) := {s(x, y)}
  let G' := G.deleteEdges S
  have hne : x ≠ y := hadj_xy.ne
  cases c' with
  | nil => exact absurd rfl hc'.ne_nil
  | @cons _ z _ hxz rest =>
    obtain ⟨hrest_path, hnot_mem⟩ := (Walk.cons_isCycle_iff rest hxz).mp hc'
    by_cases hzy : z = y
    · subst hzy
      have hrest_G' : ∀ f ∈ rest.edges, f ∉ S := fun f hf hfeq =>
        hnot_mem (Set.mem_singleton_iff.mp hfeq ▸ hf)
      let p : G'.Walk z x := rest.toDeleteEdges S hrest_G'
      have hp_path : p.IsPath :=
        Walk.IsPath.mk' (by rw [Walk.support_transfer]; exact hrest_path.support_nodup)
      refine ⟨p.reverse, hp_path.reverse, fun f => ?_⟩
      have hpedges : p.edges = rest.edges := Walk.edges_transfer rest _
      rw [Walk.edges_reverse, List.mem_reverse, hpedges, Walk.edges_cons, List.mem_cons]
    · have hrest_rev_path : rest.reverse.IsPath := hrest_path.reverse
      have hmem_rest : s(x, y) ∈ rest.edges := by
        rw [Walk.edges_cons, List.mem_cons] at hec'
        rcases hec' with hxy' | hmem_r
        · exfalso
          rcases Sym2.eq_iff.mp hxy' with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hzy h2.symm
          · exact hne h2.symm
        · exact hmem_r
      cases hrev : rest.reverse with
      | nil => exact absurd rfl hxz.ne
      | @cons _ w' _ hxw' q_rev =>
        have hmem_rev : s(x, y) ∈ (Walk.cons hxw' q_rev).edges := by
          rw [← hrev, Walk.edges_reverse, List.mem_reverse]
          exact hmem_rest
        have hnot_q : x ∉ q_rev.support := by
          have hnodup := hrest_rev_path.support_nodup
          rw [hrev, Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1
        have hnot_edge_q : s(x, y) ∉ q_rev.edges := fun h =>
          hnot_q (q_rev.fst_mem_support_of_mem_edges h)
        rw [Walk.edges_cons, List.mem_cons] at hmem_rev
        rcases hmem_rev with hxy' | hbad
        · have hw'y : w' = y := by
            rcases Sym2.eq_iff.mp hxy' with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2.symm
            · exact absurd h2.symm hne
          subst hw'y
          have hq_path : q_rev.IsPath := by
            have := hrest_rev_path
            rw [hrev] at this
            exact this.of_cons
          let p : G'.Walk w' z := q_rev.toDeleteEdges S (fun f hf hfeq =>
            hnot_edge_q (Set.mem_singleton_iff.mp hfeq ▸ hf))
          have hzx_G' : G'.Adj z x := by
            rw [deleteEdges_adj]
            refine ⟨hxz.symm, ?_⟩
            simp only [S, Set.mem_singleton_iff]
            intro hzx
            rcases Sym2.eq_iff.mp hzx with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact hzy (h1.trans h2)
            · exact hzy h1
          let p_full : G'.Walk w' x := p.concat hzx_G'
          have hp_path : p.IsPath :=
            Walk.IsPath.mk' (by rw [Walk.support_transfer]; exact hq_path.support_nodup)
          have hp_full_path : p_full.IsPath := by
            refine Walk.IsPath.concat hp_path ?_ hzx_G'
            intro hx_in_p
            have : x ∈ q_rev.support := by
              have hps : p.support = q_rev.support := Walk.support_transfer q_rev _
              rwa [hps] at hx_in_p
            exact hnot_q this
          refine ⟨p_full.reverse, hp_full_path.reverse, fun f => ?_⟩
          have hrest_edges : rest.edges = q_rev.edges.reverse ++ [s(x, w')] := by
            have hrev_eq : rest.edges.reverse = (Walk.cons hxw' q_rev).edges := by
              rw [← Walk.edges_reverse, hrev]
            simpa [Walk.edges_cons] using congrArg List.reverse hrev_eq
          have hpedges : p.edges = q_rev.edges := Walk.edges_transfer q_rev _
          rw [Walk.edges_cons, List.mem_cons, hrest_edges, List.mem_append,
            List.mem_reverse, List.mem_singleton]
          simp only [p_full, Walk.edges_reverse, List.mem_reverse, Walk.edges_concat,
            hpedges, List.concat_eq_append, List.mem_append, List.mem_singleton, Sym2.eq_swap]
          tauto
        · exact absurd hbad hnot_edge_q

private lemma cycle_edges_of_deleteEdges_isTree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {x y : V} (hadj_xy : G.Adj x y)
    {w : V} (c : G.Walk w w) (hc : c.IsCycle) (hmem : s(x, y) ∈ c.edges) :
    ∃ p : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Walk x y,
      p.IsPath ∧ ∀ f, f ∈ c.edges ↔ f = s(x, y) ∨ f ∈ p.edges := by
  have hx_mem : x ∈ c.support := Walk.fst_mem_support_of_mem_edges c hmem
  obtain ⟨p, hp, hiff⟩ := cycle_edges_of_deleteEdges_aux G hadj_xy (c.rotate x hx_mem)
    (hc.rotate hx_mem) ((c.rotate_edges x hx_mem).mem_iff.mpr hmem)
  exact ⟨p, hp, fun f => ((c.rotate_edges x hx_mem).mem_iff (a := f)).symm.trans (hiff f)⟩

omit [DecidableEq α] in
/-- Every connected finite graph with at most `|V|` edges (trees and unicyclic graphs) is a
cactus. -/
lemma Connected.isCactus_of_card_edgeFinset_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hm : G.edgeFinset.card ≤ Fintype.card α) : G.IsCactus := by
  classical
  intro u v c₁ c₂ hc₁ hc₂ ⟨e, he₁, he₂⟩
  have he_mem : e ∈ G.edgeSet := c₁.edges_subset_edgeSet he₁
  have hnot_bridge : ¬ G.IsBridge e := fun hbr =>
    (isBridge_iff_forall_cycle_notMem he_mem).mp hbr c₁ hc₁ he₁
  obtain ⟨x, y⟩ := e
  have hadj_xy : G.Adj x y := by simpa only [mem_edgeSet] using he_mem
  have hG'_conn : (G.deleteEdges ({s(x, y)} : Set (Sym2 α))).Connected :=
    hconn.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
  let G' := G.deleteEdges ({s(x, y)} : Set (Sym2 α))
  let S : Set (SimpleGraph α) := { H | H ≤ G' ∧ H.Connected }
  have hS_ne : S.Nonempty := ⟨G', le_rfl, hG'_conn⟩
  have hS_fin : S.Finite := Set.toFinite S
  obtain ⟨T, hTS, hTmin⟩ := hS_fin.exists_minimal hS_ne
  have hT_min_conn : Minimal Connected T := by
    refine ⟨hTS.2, fun H hHc hHT => ?_⟩
    exact hTmin ⟨hHT.trans hTS.1, hHc⟩ hHT
  have hT_tree : T.IsTree := isTree_of_minimal_connected hT_min_conn
  have hT_card : T.edgeFinset.card + 1 = Fintype.card α := hT_tree.card_edgeFinset
  have hG'_card : G'.edgeFinset.card + 1 ≤ Fintype.card α := by
    have hs : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr he_mem
    have hsub : G'.edgeFinset ⊆ G.edgeFinset.erase s(x, y) := by
      intro f hf
      rw [Finset.mem_erase, mem_edgeFinset]
      rw [mem_edgeFinset] at hf
      obtain ⟨a, b⟩ := f
      rw [mem_edgeSet, deleteEdges_adj] at hf
      exact ⟨hf.2, hf.1⟩
    have hle := Finset.card_le_card hsub
    have herase : (G.edgeFinset.erase s(x, y)).card + 1 = G.edgeFinset.card :=
      Finset.card_erase_add_one hs
    omega
  have hT_eq_G' : T = G' := by
    have hsub : T.edgeFinset ⊆ G'.edgeFinset := fun f hf =>
      mem_edgeFinset.mpr (edgeSet_mono hTS.1 (mem_edgeFinset.mp hf))
    have hcard_eq : T.edgeFinset.card = G'.edgeFinset.card := by
      have := Finset.card_le_card hsub
      omega
    have hfin_eq : T.edgeFinset = G'.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    ext a b
    have := Finset.ext_iff.mp hfin_eq s(a, b)
    simpa [mem_edgeFinset] using this
  have hG'_tree : G'.IsTree := hT_eq_G' ▸ hT_tree
  obtain ⟨p₁, hp₁, hiff₁⟩ := cycle_edges_of_deleteEdges_isTree G hadj_xy c₁ hc₁ he₁
  obtain ⟨p₂, hp₂, hiff₂⟩ := cycle_edges_of_deleteEdges_isTree G hadj_xy c₂ hc₂ he₂
  have hp_eq : p₁ = p₂ := (hG'_tree.existsUnique_path x y).unique hp₁ hp₂
  intro f
  rw [hiff₁ f, hiff₂ f, hp_eq]

/-! ### Matching number helpers -/

open scoped Classical in
/-- Any matching `M` of `G` has size at most `G.matchingNumber`. -/
lemma card_le_matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj]
    {M : Subgraph G} (hM : M.IsMatching) :
    (M.edgeSet.toFinset.card : ℝ) ≤ G.matchingNumber := by
  refine le_csSup ?_ ⟨M, hM, rfl⟩
  refine ⟨Fintype.card α, ?_⟩
  rintro x ⟨N, hN, rfl⟩
  have hbound := matching_card_bound G N hN
  exact Nat.cast_le.mpr (by omega)

open scoped Classical in
/-- Any matching `M` of a subgraph `H ≤ G` has size at most `G.matchingNumber`. -/
lemma card_le_matchingNumber_of_le {H G : SimpleGraph α} [DecidableRel G.Adj]
    (hHG : H ≤ G) {M : Subgraph H} (hM : M.IsMatching) :
    (M.edgeSet.toFinset.card : ℝ) ≤ G.matchingNumber := by
  let M' : Subgraph G := M.map (Hom.ofLE hHG)
  have hM' : M'.IsMatching := hM.map_ofLE hHG
  have hcard : M'.edgeSet.toFinset.card = M.edgeSet.toFinset.card := by
    refine Finset.card_bij (fun e _ => e) ?_ ?_ ?_
    · intro e he
      rw [Set.mem_toFinset] at he ⊢
      obtain ⟨a, b⟩ := e
      simpa [M', Subgraph.map_adj] using he
    · intro _ _ _ _ h; exact h
    · intro e he
      rw [Set.mem_toFinset] at he
      obtain ⟨a, b⟩ := e
      refine ⟨s(a, b), ?_, rfl⟩
      rw [Set.mem_toFinset]
      simpa [M', Subgraph.map_adj] using he
  rw [← hcard]
  exact card_le_matchingNumber G hM'

open scoped Classical in
omit [Fintype α] in
/-- A set `F` of pairwise vertex-disjoint edges of `G` whose endpoints all lie in `S` yields a
matching of `G.induce S` of cardinality at least `F.card`. -/
lemma finset_card_le_induce_matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Set α) [Fintype S] (F : Finset (Sym2 α))
    (hF_edge : ∀ e ∈ F, e ∈ G.edgeSet)
    (hF_mem : ∀ e ∈ F, ∀ v ∈ e, v ∈ S)
    (hF_disj : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) :
    (F.card : ℝ) ≤ (G.induce S).matchingNumber := by
  let M : Subgraph (G.induce S) :=
    { verts := { x : S | ∃ e ∈ F, (x : α) ∈ e }
      Adj := fun x y => s((x : α), (y : α)) ∈ F
      adj_sub := fun {x y} hxy => hF_edge _ hxy
      edge_vert := fun {x y} hxy => ⟨s((x : α), (y : α)), hxy, by simp⟩
      symm := ⟨fun {x y} hxy => by simpa [Sym2.eq_swap] using hxy⟩ }
  have hM : M.IsMatching := by
    intro x ⟨e, heF, hxe⟩
    have hex_partner : ∃ y : α, e = s((x : α), y) := by
      obtain ⟨a, b⟩ := e
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨b, rfl⟩
      · exact ⟨a, Sym2.eq_swap⟩
    obtain ⟨y, hy_eq⟩ := hex_partner
    have hyS : y ∈ S := hF_mem e heF y (by rw [hy_eq]; simp)
    refine ⟨⟨y, hyS⟩, ?_, fun z hz => ?_⟩
    · change s((x : α), y) ∈ F
      exact hy_eq ▸ heF
    · have hzx : s((x : α), (z : α)) ∈ F := hz
      have heq : s((x : α), (z : α)) = e := hF_disj _ hzx e heF x (by simp) hxe
      rw [hy_eq] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hzy⟩ | ⟨hxy, _⟩
      · exact Subtype.ext hzy
      · exfalso
        have hbad : s((x : α), y) ∈ G.edgeSet := hy_eq ▸ hF_edge e heF
        rw [mem_edgeSet] at hbad
        exact hbad.ne hxy
  have hcard : F.card ≤ M.edgeSet.toFinset.card := by
    refine Finset.card_le_card_of_surjOn (Sym2.map Subtype.val) ?_
    intro e heF
    obtain ⟨a, b⟩ := e
    have ha : a ∈ S := hF_mem _ heF a (by simp)
    have hb : b ∈ S := hF_mem _ heF b (by simp)
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
    rw [Finset.mem_coe, Set.mem_toFinset]
    exact heF
  exact (Nat.cast_le (α := ℝ).mpr hcard).trans (card_le_matchingNumber (G.induce S) hM)

/-! ### König's theorem and odd-cycle bipartiteness -/

open scoped Classical in
omit [DecidableEq α] in
/-- **König's theorem** for finite bipartite simple graphs, derived from Hall's marriage theorem:
every finite bipartite graph admits a vertex cover `C` and a matching `M` with `C.card ≤ |M|`. -/
theorem IsBipartite.exists_isVertexCover_card_le_matching (G : SimpleGraph α) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    ∃ (C : Finset α) (M : Subgraph G),
      G.IsVertexCover (C : Set α) ∧ M.IsMatching ∧ C.card ≤ M.edgeSet.toFinset.card := by
  obtain ⟨col⟩ := hbip
  let A : Finset α := Finset.univ.filter fun v => col v = 0
  let B : Finset α := Finset.univ.filter fun v => col v = 1
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    omega
  have hAB_bip : G.IsBipartiteWith (A : Set α) (B : Set α) := by
    refine ⟨Finset.disjoint_coe.mpr hAB_disj, fun u v hadj => ?_⟩
    have hne : col u ≠ col v := col.valid hadj
    rcases (by omega : col u = 0 ∨ col u = 1) with hu | hu <;>
      rcases (by omega : col v = 0 ∨ col v = 1) with hv | hv
    · exact absurd (hu.trans hv.symm) hne
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · exact absurd (hu.trans hv.symm) hne
  let covers : Finset (Finset α) := Finset.univ.filter fun C : Finset α => G.IsVertexCover (C : Set α)
  have hcovers_ne : covers.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨C, hC_mem, hC_min⟩ := covers.exists_min_image Finset.card hcovers_ne
  have hC_cov : G.IsVertexCover (C : Set α) := (Finset.mem_filter.mp hC_mem).2
  have hC_opt : ∀ C' : Finset α, G.IsVertexCover (C' : Set α) → C.card ≤ C'.card := fun C' hC' =>
    hC_min C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'⟩)
  have hall_side :
      ∀ {P Q : Finset α}, G.IsBipartiteWith (P : Set α) (Q : Set α) →
        let C_P := C ∩ P
        let C_Q := C ∩ Q
        ∃ M : Subgraph G, M.IsMatching ∧
          M.verts ⊆ (C_P : Set α) ∪ ((Q \ C_Q : Finset α) : Set α) ∧
          C_P.card ≤ M.edgeSet.toFinset.card := by
    intro P Q hPQ_bip C_P C_Q
    let H := G.between (C_P : Set α) ((Q \ C_Q : Finset α) : Set α)
    have hdisj_PQ : Disjoint (C_P : Set α) ((Q \ C_Q : Finset α) : Set α) := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro v hv1 hv2
      have h1 : v ∈ P := (Finset.mem_inter.mp hv1).2
      have h2 : v ∈ Q := (Finset.mem_sdiff.mp hv2).1
      exact Set.disjoint_left.mp hPQ_bip.disjoint h1 h2
    have hH_bip : H.IsBipartiteWith (C_P : Set α) ((Q \ C_Q : Finset α) : Set α) :=
      between_isBipartiteWith hdisj_PQ
    have hH_hall : ∀ s ⊆ (C_P : Set α),
        s.ncard ≤ (⋃ x ∈ s, H.neighborSet x).ncard := by
      intro s hs
      let S : Finset α := Finset.univ.filter fun x => x ∈ s
      have hS_coe : (S : Set α) = s := by ext x; simp [S]
      have hS_sub : S ⊆ C_P := fun x hx => hs (by simpa [S] using hx)
      let T : Finset α := (Q \ C_Q).filter fun y => ∃ x ∈ S, G.Adj x y
      have hT_sub : (T : Set α) ⊆ ⋃ x ∈ (S : Set α), H.neighborSet x := by
        intro y hy
        simp only [T, Finset.coe_filter] at hy
        rcases hy with ⟨hyQ, x, hxS, hxy⟩
        refine Set.mem_iUnion₂.mpr ⟨x, hxS, ?_⟩
        rw [mem_neighborSet]
        exact between_adj.mpr ⟨hxy, Or.inl ⟨hS_sub hxS, hyQ⟩⟩
      have hST_card : S.card ≤ T.card := by
        by_contra hlt
        push Not at hlt
        let C' : Finset α := (C \ S) ∪ T
        have hC'_cov : G.IsVertexCover (C' : Set α) := by
          intro u v hadj
          have hstep : ∀ a b : α, G.Adj a b → a ∈ P → b ∈ Q → a ∈ C' ∨ b ∈ C' := by
            intro a b hab haP hbQ
            by_cases haS : a ∈ S
            · by_cases hbQ' : b ∈ C_Q
              · right
                have hbC : b ∈ C := (Finset.mem_inter.mp hbQ').1
                have hb_not_S : b ∉ S := fun hbS =>
                  Set.disjoint_left.mp hPQ_bip.disjoint (hS_sub hbS |> Finset.mem_inter.mp |>.2) hbQ
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbC, hb_not_S⟩)
              · right
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hbQ, hbQ'⟩, a, haS, hab⟩)
            · by_cases haC : a ∈ C
              · left; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haC, haS⟩)
              · right
                have hbC : b ∈ C := (hC_cov hab).resolve_left haC
                have hb_not_S : b ∉ S := fun hbS =>
                  Set.disjoint_left.mp hPQ_bip.disjoint (hS_sub hbS |> Finset.mem_inter.mp |>.2) hbQ
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbC, hb_not_S⟩)
          rcases hPQ_bip.mem_of_adj hadj with ⟨huP, hvQ⟩ | ⟨huQ, hvP⟩
          · exact hstep u v hadj huP hvQ
          · exact (hstep v u hadj.symm hvP huQ).symm
        have hdisj_C' : Disjoint (C \ S) T := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          have hyC : y ∈ C := (Finset.mem_sdiff.mp hy1).1
          have hyT := Finset.mem_filter.mp hy2
          have hyQ : y ∈ Q := (Finset.mem_sdiff.mp hyT.1).1
          have hynot : y ∉ C_Q := (Finset.mem_sdiff.mp hyT.1).2
          exact hynot (Finset.mem_inter.mpr ⟨hyC, hyQ⟩)
        have hS_sub_C : S ⊆ C := fun x hx => (Finset.mem_inter.mp (hS_sub hx)).1
        have hS_le_C : S.card ≤ C.card := Finset.card_le_card hS_sub_C
        have hC'_card : C'.card < C.card := by
          rw [Finset.card_union_of_disjoint hdisj_C', Finset.card_sdiff_of_subset hS_sub_C]
          omega
        exact absurd (hC_opt C' hC'_cov) (not_le.mpr hC'_card)
      rw [← hS_coe, Set.ncard_coe_finset]
      exact hST_card.trans (by simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hT_sub)
    obtain ⟨M_H, hMH_verts, hMH_match⟩ := exists_isMatching_of_forall_ncard_le hH_bip hH_hall
    let M : Subgraph G := M_H.map (Hom.ofLE between_le)
    have hM_match : M.IsMatching := hMH_match.map_ofLE between_le
    have hM_verts : M.verts ⊆ (C_P : Set α) ∪ ((Q \ C_Q : Finset α) : Set α) := by
      intro v hv
      obtain ⟨w, hw⟩ := hM_match hv
      have hvw : H.Adj v w := by
        have hmap := hw.1
        dsimp only at hmap
        rw [Subgraph.map_adj] at hmap
        obtain ⟨a, b, hab, ha, hb⟩ := hmap
        subst ha
        subst hb
        exact M_H.adj_sub hab
      exact isBipartiteWith_support_subset hH_bip ⟨w, hvw⟩
    have hCP_sub : (C_P : Set α) ⊆ M.verts := fun v hv =>
      ⟨v, hMH_verts hv, rfl⟩
    have hM_card : C_P.card ≤ M.edgeSet.toFinset.card := by
      let f : α → Sym2 α := fun x =>
        if hx : x ∈ M.verts then (hM_match.toEdge ⟨x, hx⟩ : Sym2 α) else s(x, x)
      refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      · have hxM : x ∈ M.verts := hCP_sub hx
        simp only [f, dite_eq_left hxM, Finset.mem_coe, Set.mem_toFinset]
        exact (hM_match.toEdge ⟨x, hxM⟩).2
      · have hxM : x ∈ M.verts := hCP_sub hx
        have hyM : y ∈ M.verts := hCP_sub hy
        simp only [f, dite_eq_left hxM, dite_eq_left hyM] at hxy
        set wx := (hM_match hxM).choose
        set wy := (hM_match hyM).choose
        have hMx : M.Adj x wx := (hM_match hxM).choose_spec.1
        have hMy : M.Adj y wy := (hM_match hyM).choose_spec.1
        have hHx : H.Adj x wx := by
          rw [Subgraph.map_adj] at hMx
          obtain ⟨a, b, hab, ha, hb⟩ := hMx
          subst ha hb
          exact M_H.adj_sub hab
        have hwx_Q : wx ∈ (Q \ C_Q : Finset α) := hH_bip.mem_of_mem_adj hx hHx
        have h_edge_eq : s(x, wx) = s(y, wy) := hxy
        rcases Sym2.eq_iff.mp h_edge_eq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exfalso
          rw [h2] at hwx_Q
          exact Set.disjoint_left.mp hdisj_PQ hy hwx_Q
    exact ⟨M, hM_match, hM_verts, hM_card⟩
  obtain ⟨M₁, hM₁_match, hM₁_verts, hM₁_card⟩ := hall_side hAB_bip
  obtain ⟨M₂, hM₂_match, hM₂_verts, hM₂_card⟩ := hall_side hAB_bip.symm
  have hM_disj : Disjoint M₁.support M₂.support := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have h1 := hM₁_verts (M₁.support_subset_verts hv1)
    have h2 := hM₂_verts (M₂.support_subset_verts hv2)
    rcases h1 with h1A | h1B <;> rcases h2 with h2B | h2A
    · exact Set.disjoint_left.mp hAB_bip.disjoint
        (Finset.mem_inter.mp h1A).2 (Finset.mem_inter.mp h2B).2
    · exact (Finset.mem_sdiff.mp h2A).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1A).1, (Finset.mem_sdiff.mp h2A).1⟩)
    · exact (Finset.mem_sdiff.mp h1B).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2B).1, (Finset.mem_sdiff.mp h1B).1⟩)
    · exact Set.disjoint_left.mp hAB_bip.disjoint
        (Finset.mem_sdiff.mp h2A).1 (Finset.mem_sdiff.mp h1B).1
  have hM_sup_match : (M₁ ⊔ M₂).IsMatching := hM₁_match.sup hM₂_match hM_disj
  have hE_disj : Disjoint M₁.edgeSet.toFinset M₂.edgeSet.toFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Set.mem_toFinset] at he1 he2
    obtain ⟨a, b⟩ := e
    exact Set.disjoint_left.mp hM_disj ⟨b, he1⟩ ⟨b, he2⟩
  have hE_sub : M₁.edgeSet.toFinset ∪ M₂.edgeSet.toFinset ⊆ (M₁ ⊔ M₂).edgeSet.toFinset := by
    intro e he
    rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset] at he
    rw [Set.mem_toFinset]
    obtain ⟨a, b⟩ := e
    rcases he with h1 | h2
    · exact Subgraph.sup_adj.mpr (Or.inl h1)
    · exact Subgraph.sup_adj.mpr (Or.inr h2)
  have hC_split : C.card ≤ (C ∩ A).card + (C ∩ B).card := by
    have hsub : C ⊆ (C ∩ A) ∪ (C ∩ B) := by
      intro v hv
      have hcov : v ∈ A ∨ v ∈ B := by
        rcases (by omega : col v = 0 ∨ col v = 1) with hcol | hcol
        · left; simp [A, hcol]
        · right; simp [B, hcol]
      rcases hcov with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hB⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine ⟨C, M₁ ⊔ M₂, hC_cov, hM_sup_match, ?_⟩
  calc C.card
      ≤ (C ∩ A).card + (C ∩ B).card := hC_split
    _ ≤ M₁.edgeSet.toFinset.card + M₂.edgeSet.toFinset.card := Nat.add_le_add hM₁_card hM₂_card
    _ = (M₁.edgeSet.toFinset ∪ M₂.edgeSet.toFinset).card :=
        (Finset.card_union_of_disjoint hE_disj).symm
    _ ≤ (M₁ ⊔ M₂).edgeSet.toFinset.card := Finset.card_le_card hE_sub

omit [Fintype α] in
private lemma split_not_isPath {G : SimpleGraph α} :
    ∀ {v u : α} (p : G.Walk v u), ¬ p.IsPath →
      ∃ (z : α) (c : G.Walk z z) (q : G.Walk v u),
        0 < c.length ∧ c.length + q.length = p.length
  | _, _, .nil, hp => absurd Walk.IsPath.nil hp
  | a, _, .cons (v := b) hadj p', hp => by
    by_cases ha : a ∈ p'.support
    · refine ⟨a, .cons hadj (p'.takeUntil a ha), p'.dropUntil a ha, ?_, ?_⟩
      · simp
      · have hsum := congrArg Walk.length (Walk.take_spec p' ha)
        rw [Walk.length_append] at hsum
        simp only [Walk.length_cons]
        omega
    · have hp'not : ¬ p'.IsPath := fun hp' => hp ((Walk.cons_isPath_iff hadj p').mpr ⟨hp', ha⟩)
      obtain ⟨z, c, q, hpos, hlen⟩ := split_not_isPath p' hp'not
      refine ⟨z, c, .cons hadj q, hpos, ?_⟩
      rw [Walk.length_cons, Walk.length_cons]
      omega

omit [Fintype α] in
private lemma exists_odd_cycle_of_odd_walk {G : SimpleGraph α} :
    ∀ (n : ℕ) {u : α} (w : G.Walk u u), w.length = n → Odd w.length →
      ∃ (v : α) (c : G.Walk v v), c.IsCycle ∧ Odd c.length
  | n, u, w, hwn, hwodd => by
    cases w with
    | nil => simp at hwodd
    | @cons _ x _ hadj p =>
      by_cases hp : p.IsPath
      · by_cases he : s(u, x) ∉ p.edges
        · exact ⟨u, .cons hadj p, (Walk.cons_isCycle_iff p hadj).mpr ⟨hp, he⟩, hwodd⟩
        · exfalso
          rw [not_not] at he
          have hp_rev : p.reverse.IsPath := hp.reverse
          have he_rev : s(x, u) ∈ p.reverse.edges := by
            rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
            exact he
          cases hpr : p.reverse with
          | nil => exact hadj.ne rfl
          | @cons _ y _ huy q =>
            have hnot_u : u ∉ q.support := by
              have hnod := hp_rev.support_nodup
              rw [hpr, Walk.support_cons, List.nodup_cons] at hnod
              exact hnod.1
            have he_cons : s(x, u) ∈ (Walk.cons huy q).edges := hpr ▸ he_rev
            rw [Walk.edges_cons, List.mem_cons] at he_cons
            rcases he_cons with hux | hbad
            · have hyx : y = x := by
                rcases Sym2.eq_iff.mp hux with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1.symm hadj.ne
                · exact h1.symm
              subst hyx
              cases hq : q with
              | nil =>
                have hplen : p.length = 1 := by
                  have hlen := congrArg Walk.length hpr
                  rw [Walk.length_reverse, hq, Walk.length_cons, Walk.length_nil] at hlen
                  exact hlen
                rw [Walk.length_cons, hplen] at hwodd
                exact absurd hwodd (by decide)
              | @cons _ w _ hadj_q q' =>
                exfalso
                have hnod := hp_rev.support_nodup
                rw [hpr, hq, Walk.support_cons, Walk.support_cons, List.nodup_cons,
                  List.nodup_cons] at hnod
                exact hnod.2.1 q'.end_mem_support
            · rw [Sym2.eq_swap] at hbad
              exact absurd (q.fst_mem_support_of_mem_edges hbad) hnot_u
      · obtain ⟨z, c, q, hc_pos, hlen⟩ := split_not_isPath p hp
        have hc_lt : c.length < n := by
          rw [← hwn, Walk.length_cons]
          omega
        have hq_lt : (Walk.cons hadj q).length < n := by
          rw [← hwn, Walk.length_cons, Walk.length_cons]
          omega
        rcases Nat.even_or_odd c.length with hc_even | hc_odd
        · have hq_odd : Odd (Walk.cons hadj q).length := by
            rw [Nat.odd_iff]
            have h1 := Nat.odd_iff.mp hwodd
            have h2 := Nat.even_iff.mp hc_even
            rw [Walk.length_cons] at h1 ⊢
            omega
          exact exists_odd_cycle_of_odd_walk (Walk.cons hadj q).length (.cons hadj q) rfl hq_odd
        · exact exists_odd_cycle_of_odd_walk c.length c rfl hc_odd
termination_by n => n

omit [Fintype α] in
/-- If a finite simple graph is not bipartite, it contains an odd simple cycle. -/
theorem exists_odd_cycle_of_not_isBipartite (G : SimpleGraph α)
    (hnbip : ¬ G.IsBipartite) :
    ∃ (v : α) (c : G.Walk v v), c.IsCycle ∧ Odd c.length := by
  classical
  let rep : G.ConnectedComponent → α := Quot.out
  let col : α → Fin 2 := fun v => ⟨G.dist (rep (G.connectedComponentMk v)) v % 2, Nat.mod_lt _ (by decide)⟩
  have hnot_valid : ¬ ∀ ⦃u v : α⦄, G.Adj u v → col u ≠ col v := fun hv =>
    hnbip ⟨Coloring.mk col (fun {u v} hadj => hv hadj)⟩
  push Not at hnot_valid
  obtain ⟨x, y, hxy, hcol_eq⟩ := hnot_valid
  have hcomp_eq : G.connectedComponentMk x = G.connectedComponentMk y :=
    ConnectedComponent.eq.mpr hxy.reachable
  let r := rep (G.connectedComponentMk x)
  have hrx : G.Reachable r x := by
    have : G.connectedComponentMk r = G.connectedComponentMk x := Quot.out_eq _
    exact ConnectedComponent.eq.mp this
  have hry : G.Reachable r y := hrx.trans hxy.reachable
  obtain ⟨px, _, hpx_len⟩ := hrx.exists_path_of_dist
  obtain ⟨py, _, hpy_len⟩ := hry.exists_path_of_dist
  have hmod_eq : G.dist r x % 2 = G.dist r y % 2 := by
    have := congrArg Fin.val hcol_eq
    simpa [col, r, hcomp_eq] using this
  let w : G.Walk r r := px.append (Walk.cons hxy py.reverse)
  have hw_odd : Odd w.length := by
    have hlen : w.length = G.dist r x + 1 + G.dist r y := by
      simp [w, hpx_len, hpy_len]
      omega
    rw [hlen]
    rcases Nat.even_or_odd (G.dist r x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hy_even : Even (G.dist r y) := by
        rw [Nat.even_iff]
        omega
      rcases hy_even with ⟨m, hm⟩
      refine ⟨k + m, by omega⟩
    · have hy_odd : Odd (G.dist r y) := by
        rw [Nat.odd_iff]
        omega
      rcases hy_odd with ⟨m, hm⟩
      refine ⟨k + m + 1, by omega⟩
  exact exists_odd_cycle_of_odd_walk w.length w rfl hw_odd

omit [Fintype α] in
/-- A simple graph with no odd simple cycles is bipartite. -/
theorem isBipartite_of_forall_not_odd_cycle (G : SimpleGraph α)
    (h : ∀ ⦃v : α⦄ (c : G.Walk v v), c.IsCycle → Even c.length) : G.IsBipartite := by
  by_contra hnbip
  obtain ⟨v, c, hc, hodd⟩ := exists_odd_cycle_of_not_isBipartite G hnbip
  exact (Nat.not_odd_iff_even.mpr (h c hc)) hodd

/-! ### Cycle incidence and odd-cycle dichotomy -/

omit [Fintype α] [DecidableEq α] in
private lemma walk_parity_of_forall_ne {G : SimpleGraph α} (P : α → Bool) :
    ∀ {u v : α} (p : G.Walk u v),
      (∀ a b, s(a, b) ∈ p.edges → P a ≠ P b) →
      (Even p.length ↔ P u = P v)
  | _, _, .nil, _ => by simp
  | u, v, .cons (v := b) hadj p', hne => by
    have h1 : P u ≠ P b := hne u b (by simp)
    have h2 : Even p'.length ↔ P b = P v :=
      walk_parity_of_forall_ne P p' (fun x y hxy => hne x y (by simp [hxy]))
    rw [Walk.length_cons, Nat.even_add_one, h2]
    cases hPu : P u <;> cases hPb : P b <;> cases hPv : P v <;> simp_all

/-- In any odd cycle `c`, for any boolean vertex classification `P`, there exists an edge in `c`
whose two endpoints have the same `P`-value. -/
lemma exists_same_color_edge_of_odd_cycle {G : SimpleGraph α} {u : α} {c : G.Walk u u}
    (hc_odd : Odd c.length) (P : α → Bool) :
    ∃ a b : α, s(a, b) ∈ c.edges ∧ P a = P b := by
  by_contra hno
  push Not at hno
  have hne : ∀ a b, s(a, b) ∈ c.edges → P a ≠ P b := fun a b hab => hno a b hab
  have heven := (walk_parity_of_forall_ne P c hne).mpr rfl
  exact (Nat.not_odd_iff_even.mpr heven) hc_odd

omit [Fintype α] in
private lemma card_incidence_eq_two_aux {G : SimpleGraph α} {v : α} (c' : G.Walk v v)
    (hc' : c'.IsCycle) :
    (c'.edges.toFinset.filter (fun e => v ∈ e)).card = 2 := by
  cases c' with
  | nil => exact absurd rfl hc'.ne_nil
  | @cons _ a _ hva p =>
    obtain ⟨hp_path, hva_not_mem⟩ := (Walk.cons_isCycle_iff p hva).mp hc'
    cases hpr : p.reverse with
    | nil => exact absurd rfl hva.ne
    | @cons _ b _ hvb q =>
      have hq_not_v : v ∉ q.support := by
        have hnod := hp_path.reverse.support_nodup
        rw [hpr, Walk.support_cons, List.nodup_cons] at hnod
        exact hnod.1
      have hq_not_inc : ∀ e ∈ q.edges, v ∉ e := by
        intro e he hv_in
        obtain ⟨x, y⟩ := e
        rw [Sym2.mem_iff] at hv_in
        rcases hv_in with rfl | rfl
        · exact hq_not_v (q.fst_mem_support_of_mem_edges he)
        · exact hq_not_v (q.snd_mem_support_of_mem_edges he)
      have hset : (Walk.cons hva p).edges.toFinset.filter (fun e => v ∈ e) = {s(v, a), s(v, b)} := by
        ext e
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he_in, hv_in⟩
          rw [Walk.edges_cons, List.mem_cons] at he_in
          rcases he_in with rfl | he_p
          · exact Or.inl rfl
          · have he_rev : e ∈ (Walk.cons hvb q).edges := by
              rw [← hpr, Walk.edges_reverse, List.mem_reverse]
              exact he_p
            rw [Walk.edges_cons, List.mem_cons] at he_rev
            rcases he_rev with rfl | he_q
            · exact Or.inr rfl
            · exact absurd hv_in (hq_not_inc e he_q)
        · rintro (rfl | rfl)
          · exact ⟨by simp [Walk.edges_cons], by simp⟩
          · refine ⟨?_, by simp⟩
            rw [Walk.edges_cons, List.mem_cons]
            right
            have : s(v, b) ∈ p.reverse.edges := by rw [hpr]; simp [Walk.edges_cons]
            rwa [Walk.edges_reverse, List.mem_reverse] at this
      have hne_edges : s(v, a) ≠ s(v, b) := by
        intro heq
        apply hva_not_mem
        have : s(v, b) ∈ p.reverse.edges := by rw [hpr]; simp [Walk.edges_cons]
        rw [Walk.edges_reverse, List.mem_reverse] at this
        exact heq ▸ this
      rw [hset, Finset.card_pair hne_edges]

omit [Fintype α] in
/-- In any simple cycle `c`, every vertex on `c` has exactly two distinct incident edges in
`c.edges`. -/
lemma card_incidence_eq_two_of_isCycle {G : SimpleGraph α} {u v : α} {c : G.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) :
    (c.edges.toFinset.filter (fun e => v ∈ e)).card = 2 := by
  have hedges_eq : (c.rotate v hv).edges.toFinset = c.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset]
    exact (c.rotate_edges v hv).mem_iff
  rw [← hedges_eq]
  exact card_incidence_eq_two_aux (c.rotate v hv) (hc.rotate hv)

/-! ### A bound by vertex covers after edge deletion -/

open scoped Classical in
private theorem two_domination_cover_union (G : SimpleGraph α) [DecidableRel G.Adj]
    (F₁ F₂ : Finset (Sym2 α))
    (C U : Finset α)
    (hcovRes : (G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))).IsVertexCover (C : Set α))
    (hcovF2 : ∀ e ∈ F₂, ∃ u ∈ U, u ∈ e)
    (hsurv : ∀ v : α, 2 ≤ G.degree v → v ∉ C → v ∉ U →
      2 ≤ (G.deleteEdges (F₁ : Set (Sym2 α))).degree v) :
    let V₁ := Finset.univ.filter fun v => G.degree v ≤ 1
    G.kDominationNumber 2 ≤ (C ∪ U ∪ V₁).card := by
  intro V₁
  let D : Finset α := C ∪ U ∪ V₁
  have hD_2dom : G.IsKDominating 2 D := by
    intro v hvD
    have hvC : v ∉ C := fun h => hvD (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvU : v ∉ U := fun h => hvD (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvV1 : v ∉ V₁ := fun h => hvD (Finset.mem_union_right _ h)
    have hv_deg_ne1 : ¬ G.degree v ≤ 1 := fun h1 =>
      hvV1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hv_deg2 : 2 ≤ G.degree v := by omega
    have hv_surv : 2 ≤ (G.deleteEdges (F₁ : Set (Sym2 α))).degree v := hsurv v hv_deg2 hvC hvU
    have hsub : (G.deleteEdges (F₁ : Set (Sym2 α))).neighborFinset v ⊆ D.filter (G.Adj v) := by
      intro w hw
      rw [mem_neighborFinset, deleteEdges_adj] at hw
      refine Finset.mem_filter.mpr ⟨?_, hw.1⟩
      by_cases hf2 : s(v, w) ∈ F₂
      · obtain ⟨u, huU, hu_in⟩ := hcovF2 s(v, w) hf2
        rw [Sym2.mem_iff] at hu_in
        rcases hu_in with rfl | rfl
        · exact absurd huU hvU
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ huU)
      · have hadj_res : (G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))).Adj v w := by
          rw [deleteEdges_adj]
          exact ⟨hw.1, by simp [hw.2, hf2]⟩
        rcases hcovRes hadj_res with hvC' | hwC'
        · exact absurd hvC' hvC
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwC')
    have hcard_le : (G.deleteEdges (F₁ : Set (Sym2 α))).degree v ≤ (D.filter (G.Adj v)).card := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    omega
  exact kDominationNumber_le_of_isKDominating G hD_2dom

open scoped Classical in
private theorem two_domination_cover (G : SimpleGraph α) [DecidableRel G.Adj]
    (F₁ F₂ : Finset (Sym2 α))
    (C U : Finset α)
    (hcovRes : (G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))).IsVertexCover (C : Set α))
    (hcovF2 : ∀ e ∈ F₂, ∃ u ∈ U, u ∈ e)
    (hsurv : ∀ v : α, 2 ≤ G.degree v → v ∉ C → v ∉ U →
      2 ≤ (G.deleteEdges (F₁ : Set (Sym2 α))).degree v) :
    let V₁ := Finset.univ.filter fun v => G.degree v ≤ 1
    G.kDominationNumber 2 ≤ C.card + U.card + V₁.card := by
  intro V₁
  calc G.kDominationNumber 2
      ≤ (C ∪ U ∪ V₁).card := two_domination_cover_union G F₁ F₂ C U hcovRes hcovF2 hsurv
    _ ≤ (C ∪ U).card + V₁.card := Finset.card_union_le _ _
    _ ≤ C.card + U.card + V₁.card := Nat.add_le_add_right (Finset.card_union_le _ _) _

open scoped Classical in
/-- A sufficient condition for two-domination.
if `F₁, F₂ ⊆ G.edgeFinset`, `C` is a vertex cover of `G \ (F₁ ∪ F₂)`, `U` is a vertex cover of `F₂`,
every vertex `v ∉ C ∪ U` with `G.degree v ≥ 2` keeps `(G.deleteEdges F₁).degree v ≥ 2`, and
`1 ≤ G.minDegree`, then `D := C ∪ U ∪ V₁(G)` is a `2`-dominating set of `G` and
`G.kDominationNumber 2 ≤ C.card + U.card + Ad.card`. -/
theorem kDominationNumber_two_le_of_edgeExcision (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) (F₁ F₂ : Finset (Sym2 α))
    (C U : Finset α)
    (hcovRes : (G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))).IsVertexCover (C : Set α))
    (hcovF2 : ∀ e ∈ F₂, ∃ u ∈ U, u ∈ e)
    (hsurv : ∀ v : α, 2 ≤ G.degree v → v ∉ C → v ∉ U →
      2 ≤ (G.deleteEdges (F₁ : Set (Sym2 α))).degree v) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    G.kDominationNumber 2 ≤ C.card + U.card + Ad.card := by
  intro Ad
  let V₁ : Finset α := Finset.univ.filter fun v => G.degree v = 1
  have hV1_le : V₁.card ≤ Ad.card := by
    refine Finset.card_le_card fun v hv => ?_
    have hv1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
    have hmin_le : G.minDegree ≤ 1 := hv1 ▸ G.minDegree_le_degree v
    have hmin_eq : G.minDegree = 1 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1.trans hmin_eq.symm⟩
  have heq : (Finset.univ.filter fun v => G.degree v ≤ 1) = V₁ := by
    ext v
    have h := hδ.trans (G.minDegree_le_degree v)
    simp [V₁]; omega
  have h := two_domination_cover G F₁ F₂ C U hcovRes hcovF2 hsurv
  dsimp only at h
  rw [heq] at h
  exact h.trans (Nat.add_le_add_left hV1_le _)

/-! ### WOWII 392e on cactus, unicyclic, bipartite, and tree graphs -/

private def CactusExcisionValid (G : SimpleGraph α) [DecidableRel G.Adj]
    (F₁ F₂ : Finset (Sym2 α)) : Prop :=
  F₁ ⊆ G.edgeFinset ∧
  F₂ ⊆ G.edgeFinset ∧
  Disjoint F₁ F₂ ∧
  (∀ e ∈ F₁, (∀ v ∈ e, 3 ≤ G.degree v) ∧ ∃ (w : α) (c : G.Walk w w), c.IsCycle ∧ Odd c.length ∧ e ∈ c.edges) ∧
  (∀ e ∈ F₂, (∀ v ∈ e, G.degree v = 2) ∧ ∃ (w : α) (c : G.Walk w w), c.IsCycle ∧ Odd c.length ∧ e ∈ c.edges) ∧
  (∀ e₁ ∈ F₁ ∪ F₂, ∀ e₂ ∈ F₁ ∪ F₂, e₁ ≠ e₂ →
    ∀ (w : α) (c : G.Walk w w), c.IsCycle → Odd c.length → e₁ ∈ c.edges → e₂ ∉ c.edges)

private lemma cactus_excision_exists (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcactus : G.OddCyclesEdgeDisjoint) :
    ∀ k (F₁ F₂ : Finset (Sym2 α)),
      (G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))).edgeFinset.card = k →
      CactusExcisionValid G F₁ F₂ →
      ∃ F₁' F₂', CactusExcisionValid G F₁' F₂' ∧
        (G.deleteEdges ((F₁' ∪ F₂' : Finset (Sym2 α)) : Set (Sym2 α))).IsBipartite
  | k, F₁, F₂, hcard, hval => by
    classical
    let H := G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))
    by_cases hbip : H.IsBipartite
    · exact ⟨F₁, F₂, hval, hbip⟩
    · obtain ⟨v, cH, hcH, hcH_odd⟩ := exists_odd_cycle_of_not_isBipartite H hbip
      have hHG : H ≤ G := deleteEdges_le _
      let cG : G.Walk v v := cH.mapLe hHG
      have hcG : cG.IsCycle := hcH.mapLe hHG
      have hcG_odd : Odd cG.length := by simpa [cG] using hcH_odd
      have hnot_in_F : ∀ e ∈ cG.edges, e ∉ F₁ ∪ F₂ := by
        intro e heG heF
        have heH : e ∈ cH.edges := by simpa [cG] using heG
        have heH_set : e ∈ H.edgeSet := cH.edges_subset_edgeSet heH
        obtain ⟨a, b⟩ := e
        rw [mem_edgeSet, deleteEdges_adj] at heH_set
        exact heH_set.2 (by simpa using heF)
      have hno_shared_cycle : ∀ e ∈ cG.edges, ∀ e' ∈ F₁ ∪ F₂,
          ∀ (w : α) (c' : G.Walk w w), c'.IsCycle → Odd c'.length → e ∈ c'.edges → e' ∉ c'.edges := by
        intro e heG e' heF w c' hc' hodd' he_in_c' he'_in_c'
        have hsame := hcactus cG c' hcG hc' hcG_odd hodd' ⟨e, heG, he_in_c'⟩
        have he'_in_cG : e' ∈ cG.edges := (hsame e').mpr he'_in_c'
        exact hnot_in_F e' he'_in_cG heF
      have hdeg_ge2 : ∀ x ∈ cG.support, 2 ≤ G.degree x := by
        intro x hx
        have h2 := card_incidence_eq_two_of_isCycle hcG hx
        have hsub : cG.edges.toFinset.filter (fun e => x ∈ e) ⊆ G.incidenceFinset x := by
          intro e he
          rw [Finset.mem_filter, List.mem_toFinset] at he
          obtain ⟨u, w⟩ := e
          rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
          exact ⟨G.mem_edgeSet.mp (cG.edges_subset_edgeSet he.1), Sym2.mem_iff.mp he.2⟩
        rw [← card_incidenceFinset_eq_degree]
        exact h2 ▸ Finset.card_le_card hsub
      obtain ⟨a, b, hab_edges, hPeq⟩ := exists_same_color_edge_of_odd_cycle hcG_odd
        (fun x => decide (3 ≤ G.degree x))
      let e := s(a, b)
      have he_mem_G : e ∈ G.edgeFinset := mem_edgeFinset.mpr (cG.edges_subset_edgeSet hab_edges)
      have he_not_F : e ∉ F₁ ∪ F₂ := hnot_in_F e hab_edges
      have he_in_H : e ∈ H.edgeFinset := by
        rw [mem_edgeFinset]
        have heH : e ∈ cH.edges := by simpa [cG] using hab_edges
        exact cH.edges_subset_edgeSet heH
      have ha_sup : a ∈ cG.support := cG.fst_mem_support_of_mem_edges hab_edges
      have hb_sup : b ∈ cG.support := cG.snd_mem_support_of_mem_edges hab_edges
      have ha_deg2 : 2 ≤ G.degree a := hdeg_ge2 a ha_sup
      have hb_deg2 : 2 ≤ G.degree b := hdeg_ge2 b hb_sup
      rcases hval with ⟨hF1_sub, hF2_sub, hdisj, hF1_prop, hF2_prop, hF_no2⟩
      by_cases ha3 : 3 ≤ G.degree a
      · have hb3 : 3 ≤ G.degree b := by
          have : decide (3 ≤ G.degree b) = true := by rw [← hPeq]; simp [ha3]
          exact decide_eq_true_eq.mp this
        let F₁' := insert e F₁
        have he_not_F2 : e ∉ F₂ := fun h => he_not_F (Finset.mem_union_right _ h)
        have hval' : CactusExcisionValid G F₁' F₂ := by
          refine ⟨Finset.insert_subset_iff.mpr ⟨he_mem_G, hF1_sub⟩, hF2_sub,
            Finset.disjoint_insert_left.mpr ⟨he_not_F2, hdisj⟩, ?_, hF2_prop, ?_⟩
          · intro f hf
            rw [Finset.mem_insert] at hf
            rcases hf with rfl | hf1
            · refine ⟨fun z hz => ?_, v, cG, hcG, hcG_odd, hab_edges⟩
              rw [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl <;> assumption
            · exact hF1_prop f hf1
          · intro e₁ he₁ e₂ he₂ hne w c hc ho he₁_in he₂_in
            have he1' : e₁ = e ∨ e₁ ∈ F₁ ∪ F₂ := by simpa [F₁'] using he₁
            have he2' : e₂ = e ∨ e₂ ∈ F₁ ∪ F₂ := by simpa [F₁'] using he₂
            rcases he1' with rfl | h1 <;> rcases he2' with rfl | h2
            · exact absurd rfl hne
            · exact hno_shared_cycle e hab_edges e₂ h2 w c hc ho he₁_in he₂_in
            · exact hno_shared_cycle e hab_edges e₁ h1 w c hc ho he₂_in he₁_in
            · exact hF_no2 e₁ h1 e₂ h2 hne w c hc ho he₁_in he₂_in
        let H' := G.deleteEdges ((F₁' ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))
        have hH'_sub : H'.edgeFinset ⊆ H.edgeFinset.erase e := by
          intro f hf
          rw [Finset.mem_erase, mem_edgeFinset]
          rw [mem_edgeFinset] at hf
          obtain ⟨x, y⟩ := f
          rw [mem_edgeSet, deleteEdges_adj] at hf
          refine ⟨fun hfe => hf.2 (by simp [F₁', hfe]), ?_⟩
          rw [mem_edgeSet, deleteEdges_adj]
          exact ⟨hf.1, fun h => hf.2 (by
            simp only [Finset.mem_coe, Finset.mem_union, F₁', Finset.mem_insert] at h ⊢
            tauto)⟩
        have hcard' : H'.edgeFinset.card < k := by
          rw [← hcard]
          exact (Finset.card_le_card hH'_sub).trans_lt (Finset.card_erase_lt_of_mem he_in_H)
        exact cactus_excision_exists G hcactus H'.edgeFinset.card F₁' F₂ rfl hval'
      · have ha2 : G.degree a = 2 := by omega
        have hb2 : G.degree b = 2 := by
          have hb_lt3 : ¬ 3 ≤ G.degree b := by
            intro h3
            have : decide (3 ≤ G.degree a) = true := by rw [hPeq]; simp [h3]
            exact ha3 (decide_eq_true_eq.mp this)
          omega
        let F₂' := insert e F₂
        have he_not_F1 : e ∉ F₁ := fun h => he_not_F (Finset.mem_union_left _ h)
        have hval' : CactusExcisionValid G F₁ F₂' := by
          refine ⟨hF1_sub, Finset.insert_subset_iff.mpr ⟨he_mem_G, hF2_sub⟩,
            Finset.disjoint_insert_right.mpr ⟨he_not_F1, hdisj⟩, hF1_prop, ?_, ?_⟩
          · intro f hf
            rw [Finset.mem_insert] at hf
            rcases hf with rfl | hf2
            · refine ⟨fun z hz => ?_, v, cG, hcG, hcG_odd, hab_edges⟩
              rw [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl <;> assumption
            · exact hF2_prop f hf2
          · intro e₁ he₁ e₂ he₂ hne w c hc ho he₁_in he₂_in
            have he1' : e₁ = e ∨ e₁ ∈ F₁ ∪ F₂ := by simpa [F₂'] using he₁
            have he2' : e₂ = e ∨ e₂ ∈ F₁ ∪ F₂ := by simpa [F₂'] using he₂
            rcases he1' with rfl | h1 <;> rcases he2' with rfl | h2
            · exact absurd rfl hne
            · exact hno_shared_cycle e hab_edges e₂ h2 w c hc ho he₁_in he₂_in
            · exact hno_shared_cycle e hab_edges e₁ h1 w c hc ho he₂_in he₁_in
            · exact hF_no2 e₁ h1 e₂ h2 hne w c hc ho he₁_in he₂_in
        let H' := G.deleteEdges ((F₁ ∪ F₂' : Finset (Sym2 α)) : Set (Sym2 α))
        have hH'_sub : H'.edgeFinset ⊆ H.edgeFinset.erase e := by
          intro f hf
          rw [Finset.mem_erase, mem_edgeFinset]
          rw [mem_edgeFinset] at hf
          obtain ⟨x, y⟩ := f
          rw [mem_edgeSet, deleteEdges_adj] at hf
          refine ⟨fun hfe => hf.2 (by simp [F₂', hfe]), ?_⟩
          rw [mem_edgeSet, deleteEdges_adj]
          exact ⟨hf.1, fun h => hf.2 (by
            simp only [Finset.mem_coe, Finset.mem_union, F₂', Finset.mem_insert] at h ⊢
            tauto)⟩
        have hcard' : H'.edgeFinset.card < k := by
          rw [← hcard]
          exact (Finset.card_le_card hH'_sub).trans_lt (Finset.card_erase_lt_of_mem he_in_H)
        exact cactus_excision_exists G hcactus H'.edgeFinset.card F₁ F₂' rfl hval'
termination_by k => k
decreasing_by
  all_goals exact hcard'

private lemma cactus_surviving_degree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcactus : G.OddCyclesEdgeDisjoint) {F₁ F₂ : Finset (Sym2 α)} (hval : CactusExcisionValid G F₁ F₂)
    (v : α) (hv_deg2 : 2 ≤ G.degree v) :
    2 ≤ (G.deleteEdges (F₁ : Set (Sym2 α))).degree v := by
  classical
  rcases hval with ⟨hF1_sub, _, _, hF1_prop, _, hF_no2⟩
  let S_v := F₁.filter fun e => v ∈ e
  have hdeg_eq : (G.deleteEdges (F₁ : Set (Sym2 α))).degree v + S_v.card = G.degree v := by
    rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree]
    have hpart : G.incidenceFinset v =
        (G.deleteEdges (F₁ : Set (Sym2 α))).incidenceFinset v ∪ S_v := by
      ext e
      obtain ⟨x, y⟩ := e
      simp only [mem_incidenceFinset, mk'_mem_incidenceSet_iff, Finset.mem_union, Finset.mem_filter, S_v,
        deleteEdges_adj, Finset.mem_coe, Sym2.mem_iff]
      constructor
      · rintro ⟨hadj, hv_in⟩
        by_cases heF1 : s(x, y) ∈ F₁
        · exact Or.inr ⟨heF1, hv_in⟩
        · exact Or.inl ⟨⟨hadj, heF1⟩, hv_in⟩
      · rintro (⟨⟨hadj, _⟩, hv_in⟩ | ⟨heF1, hv_in⟩)
        · exact ⟨hadj, hv_in⟩
        · have he_edge : s(x, y) ∈ G.edgeSet := mem_edgeFinset.mp (hF1_sub heF1)
          exact ⟨G.mem_edgeSet.mp he_edge, hv_in⟩
    have hdisj_inc : Disjoint ((G.deleteEdges (F₁ : Set (Sym2 α))).incidenceFinset v) S_v := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, y⟩ := e
      rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff, deleteEdges_adj] at he1
      exact he1.1.2 (Finset.mem_filter.mp he2).1
    rw [hpart, Finset.card_union_of_disjoint hdisj_inc]
  by_cases hS0 : S_v.card = 0
  · omega
  by_cases hS1 : S_v.card = 1
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hS1
    have he_mem : e ∈ S_v := he ▸ Finset.mem_singleton_self e
    have hv_deg3 : 3 ≤ G.degree v :=
      (hF1_prop e (Finset.mem_filter.mp he_mem).1).1 v (Finset.mem_filter.mp he_mem).2
    omega
  have hex_inc : ∀ e ∈ S_v, ∃ I : Finset (Sym2 α),
      I ⊆ G.incidenceFinset v ∧ I.card = 2 ∧
      ∃ (w : α) (c : G.Walk w w), c.IsCycle ∧ Odd c.length ∧ e ∈ c.edges ∧ I = c.edges.toFinset.filter (fun f => v ∈ f) := by
    intro e he
    obtain ⟨_, w, c, hc, ho, hec⟩ := hF1_prop e (Finset.mem_filter.mp he).1
    have hv_sup : v ∈ c.support := by
      have hve := (Finset.mem_filter.mp he).2
      obtain ⟨a, b⟩ := e
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges hec
      · exact c.snd_mem_support_of_mem_edges hec
    refine ⟨c.edges.toFinset.filter (fun f => v ∈ f), ?_, card_incidence_eq_two_of_isCycle hc hv_sup,
      w, c, hc, ho, hec, rfl⟩
    intro f hf
    rw [Finset.mem_filter, List.mem_toFinset] at hf
    obtain ⟨a, b⟩ := f
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
    exact ⟨G.mem_edgeSet.mp (c.edges_subset_edgeSet hf.1), Sym2.mem_iff.mp hf.2⟩
  choose I hI_sub hI_card w_of c_of hc_of ho_of he_in_c hI_eq using hex_inc
  have htwo_le : 2 * S_v.card ≤ G.degree v := by
    have hdisj_att : ∀ e₁ ∈ S_v.attach, ∀ e₂ ∈ S_v.attach, e₁ ≠ e₂ →
        Disjoint (I e₁.1 e₁.2) (I e₂.1 e₂.2) := by
      intro e₁ _ e₂ _ hne
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have hfc1 : f ∈ (c_of e₁.1 e₁.2).edges := by
        have := hI_eq e₁.1 e₁.2 ▸ hf1
        exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1
      have hfc2 : f ∈ (c_of e₂.1 e₂.2).edges := by
        have := hI_eq e₂.1 e₂.2 ▸ hf2
        exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1
      have hsame := hcactus (c_of e₁.1 e₁.2) (c_of e₂.1 e₂.2)
        (hc_of e₁.1 e₁.2) (hc_of e₂.1 e₂.2)
        (ho_of e₁.1 e₁.2) (ho_of e₂.1 e₂.2) ⟨f, hfc1, hfc2⟩
      have he2_in_c1 : e₂.1 ∈ (c_of e₁.1 e₁.2).edges := (hsame e₂.1).mpr (he_in_c e₂.1 e₂.2)
      have hne_val : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
      exact hF_no2 e₁.1 (Finset.mem_union_left _ (Finset.mem_filter.mp e₁.2).1)
        e₂.1 (Finset.mem_union_left _ (Finset.mem_filter.mp e₂.2).1)
        hne_val _ (c_of e₁.1 e₁.2) (hc_of e₁.1 e₁.2) (ho_of e₁.1 e₁.2)
        (he_in_c e₁.1 e₁.2) he2_in_c1
    calc 2 * S_v.card
        = ∑ _e ∈ S_v.attach, 2 := by simp [mul_comm]
      _ = ∑ e ∈ S_v.attach, (I e.1 e.2).card := Finset.sum_congr rfl fun e _ => (hI_card e.1 e.2).symm
      _ = (S_v.attach.biUnion fun e => I e.1 e.2).card := (Finset.card_biUnion hdisj_att).symm
      _ ≤ (G.incidenceFinset v).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun e _ => hI_sub e.1 e.2)
      _ = G.degree v := card_incidenceFinset_eq_degree G v
  omega

private lemma cactus_F2_disjoint (G : SimpleGraph α) [DecidableRel G.Adj]
    {F₁ F₂ : Finset (Sym2 α)} (hval : CactusExcisionValid G F₁ F₂) :
    ∀ e₁ ∈ F₂, ∀ e₂ ∈ F₂, ∀ v, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
  classical
  rcases hval with ⟨_, hF2_sub, _, _, hF2_prop, hF_no2⟩
  intro e₁ he₁ e₂ he₂ v hv1 hv2
  by_contra hne
  obtain ⟨hdeg2, w, c₁, hc₁, ho₁, he₁_in⟩ := hF2_prop e₁ he₁
  have hv_deg2 : G.degree v = 2 := hdeg2 v hv1
  have hv_sup : v ∈ c₁.support := by
    obtain ⟨a, b⟩ := e₁
    rw [Sym2.mem_iff] at hv1
    rcases hv1 with rfl | rfl
    · exact c₁.fst_mem_support_of_mem_edges he₁_in
    · exact c₁.snd_mem_support_of_mem_edges he₁_in
  let inc := c₁.edges.toFinset.filter (fun f => v ∈ f)
  have hinc_sub : inc ⊆ G.incidenceFinset v := fun f hf => by
    rw [Finset.mem_filter, List.mem_toFinset] at hf
    obtain ⟨a, b⟩ := f
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
    exact ⟨G.mem_edgeSet.mp (c₁.edges_subset_edgeSet hf.1), Sym2.mem_iff.mp hf.2⟩
  have hinc_card : inc.card = 2 := card_incidence_eq_two_of_isCycle hc₁ hv_sup
  have hinc_eq : inc = G.incidenceFinset v :=
    Finset.eq_of_subset_of_card_le hinc_sub (by rw [card_incidenceFinset_eq_degree, hv_deg2, hinc_card])
  have he2_inc : e₂ ∈ G.incidenceFinset v := by
    obtain ⟨a, b⟩ := e₂
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
    exact ⟨G.mem_edgeSet.mp (mem_edgeFinset.mp (hF2_sub he₂)), Sym2.mem_iff.mp hv2⟩
  have he2_in_c1 : e₂ ∈ c₁.edges := by
    rw [← hinc_eq] at he2_inc
    exact List.mem_toFinset.mp (Finset.mem_filter.mp he2_inc).1
  exact hF_no2 e₁ (Finset.mem_union_right _ he₁) e₂ (Finset.mem_union_right _ he₂)
    hne w c₁ hc₁ ho₁ he₁_in he2_in_c1

open scoped Classical in
private theorem odd_cycle_cover_cost (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcactus : G.OddCyclesEdgeDisjoint) (T : Finset α)
    (hT : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b = 2 → a ∈ T)
    (p : ℝ) (hp : ∀ H : SimpleGraph α, H ≤ G → H.IsBipartite →
      ∃ C : Finset α, H.IsVertexCover (C : Set α) ∧
        (∀ v, G.degree v ≤ 1 → v ∈ C) ∧ (C.card : ℝ) ≤ p) :
    (G.kDominationNumber 2 : ℝ) ≤ p + (G.induce (↑T : Set α)).matchingNumber := by
  have hinit : CactusExcisionValid G ∅ ∅ := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hcard_init : (G.deleteEdges ((∅ ∪ ∅ : Finset (Sym2 α)) : Set (Sym2 α))).edgeFinset.card =
      G.edgeFinset.card := by
    simp
  obtain ⟨F₁, F₂, hval, hres_bip⟩ :=
    cactus_excision_exists G hcactus G.edgeFinset.card ∅ ∅ hcard_init hinit
  let H := G.deleteEdges ((F₁ ∪ F₂ : Finset (Sym2 α)) : Set (Sym2 α))
  obtain ⟨C, hC_cov, hlow, hprice⟩ := hp H (deleteEdges_le _) hres_bip
  let U : Finset α := F₂.image fun e => e.out.1
  have hU_cov : ∀ e ∈ F₂, ∃ u ∈ U, u ∈ e := fun e he =>
    ⟨e.out.1, Finset.mem_image_of_mem _ he,
      Eq.subst (motive := fun x => e.out.1 ∈ x) e.out_eq (Sym2.mem_mk_left _ _)⟩
  have hU_le : U.card ≤ F₂.card := Finset.card_image_le
  have hsurv : ∀ v : α, 2 ≤ G.degree v → v ∉ C → v ∉ U →
      2 ≤ (G.deleteEdges (F₁ : Set (Sym2 α))).degree v :=
    fun v hv _ _ => cactus_surviving_degree G hcactus hval v hv
  have hF2_edge : ∀ e ∈ F₂, e ∈ G.edgeSet := fun e he => mem_edgeFinset.mp (hval.2.1 he)
  have hF2_mem : ∀ e ∈ F₂, ∀ v ∈ e, v ∈ (T : Set α) := by
    intro e he v hv
    obtain ⟨a, b⟩ := e
    have hab : G.Adj a b := by simpa only [mem_edgeSet] using hF2_edge _ he
    have hdeg := (hval.2.2.2.2.1 _ he).1
    have ha : G.degree a = 2 := hdeg a (by simp)
    have hb : G.degree b = 2 := hdeg b (by simp)
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hT _ _ hab ha hb
    · exact hT _ _ hab.symm hb ha
  have hF2_disj := cactus_F2_disjoint G hval
  let L := Finset.univ.filter fun v => G.degree v ≤ 1
  have hsub : L ⊆ C ∪ U := fun v hv => Finset.mem_union_left _ (hlow v (Finset.mem_filter.mp hv).2)
  have hdom : G.kDominationNumber 2 ≤ (C ∪ U ∪ L).card :=
    two_domination_cover_union G F₁ F₂ C U hC_cov hU_cov hsurv
  rw [Finset.union_eq_left.mpr hsub] at hdom
  have hsmall : G.kDominationNumber 2 ≤ C.card + U.card := hdom.trans (Finset.card_union_le _ _)
  have hU_le_T : (U.card : ℝ) ≤ (G.induce (↑T : Set α)).matchingNumber :=
    (Nat.cast_le (α := ℝ).mpr hU_le).trans
      (finset_card_le_induce_matchingNumber G (↑T : Set α) F₂ hF2_edge hF2_mem hF2_disj)
  calc (G.kDominationNumber 2 : ℝ)
      ≤ (C.card : ℝ) + U.card := by exact_mod_cast hsmall
    _ ≤ _ := add_le_add hprice hU_le_T

open scoped Classical in
private theorem odd_cycle_bound_aux (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcactus : G.OddCyclesEdgeDisjoint) (T : Finset α)
    (hT : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b = 2 → a ∈ T) :
    let L := Finset.univ.filter fun v => G.degree v ≤ 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑T : Set α)).matchingNumber + L.card := by
  intro L
  rw [add_right_comm]
  apply odd_cycle_cover_cost G hcactus T hT
  intro H hHG hbip
  classical
  obtain ⟨C, M, hc, hm, hn⟩ := hbip.exists_isVertexCover_card_le_matching H
  refine ⟨C ∪ L, ?_, fun v hv => Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), ?_⟩
  · intro a b hab
    exact (hc hab).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  · have hprice : (C.card : ℝ) ≤ G.matchingNumber :=
      (Nat.cast_le (α := ℝ).mpr hn).trans (card_le_matchingNumber_of_le hHG hm)
    exact (show ((C ∪ L).card : ℝ) ≤ (C.card : ℝ) + L.card by
      exact_mod_cast Finset.card_union_le C L).trans (add_le_add hprice le_rfl)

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
  apply odd_cycle_cover_cost G h T hT
  intro H hHG hbip
  classical
  let R : Set α := ↑Sᶜ
  let K := H.induce R
  have hb : K.IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨⟨fun v => c v.val, fun {_ _} hxy => c.valid hxy⟩⟩
  obtain ⟨C, M, hc, hm, hn⟩ := hb.exists_isVertexCover_card_le_matching K
  let D := S ∪ C.image Subtype.val
  refine ⟨D, ?_, fun v hv => Finset.mem_union_left _ (hS v hv), ?_⟩
  · intro a b hab
    by_cases ha : a ∈ S
    · exact Or.inl (Finset.mem_union_left _ ha)
    by_cases hb' : b ∈ S
    · exact Or.inr (Finset.mem_union_left _ hb')
    let x : R := ⟨a, Finset.mem_compl.mpr ha⟩
    let y : R := ⟨b, Finset.mem_compl.mpr hb'⟩
    have hxy : K.Adj x y := hab
    rcases hc hxy with hx | hy
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
  · have hle : K ≤ G.induce R := fun {_ _} hadj => hHG hadj
    have hprice : (C.card : ℝ) ≤ (G.induce R).matchingNumber :=
      (Nat.cast_le (α := ℝ).mpr hn).trans (card_le_matchingNumber_of_le hle hm)
    have hcard : D.card ≤ S.card + C.card :=
      (Finset.card_union_le S (C.image Subtype.val)).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact (show (D.card : ℝ) ≤ (S.card : ℝ) + C.card by exact_mod_cast hcard).trans
      (add_le_add le_rfl hprice)

open scoped Classical in
/-- In particular the first matching may omit *all* minimum-degree vertices. -/
theorem OddCyclesEdgeDisjoint.two_domination_delete_min (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.OddCyclesEdgeDisjoint) (hδ : 1 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    (G.kDominationNumber 2 : ℝ) ≤ Ad.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
      (G.induce (↑A2 : Set α)).matchingNumber := by
  intro Ad A2
  refine h.two_domination_prepaid G Ad A2 ?_ (fun _ _ _ ha _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  intro v hv
  have hv' := G.minDegree_le_degree v
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

open scoped Classical in
/-- For every finite graph with edge-disjoint odd cycles, the matching correction only
needs edges with both endpoints of degree two. Isolated vertices are allowed. -/
theorem OddCyclesEdgeDisjoint.two_domination_degree_two_bound (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.OddCyclesEdgeDisjoint) :
    let L := Finset.univ.filter fun v => G.degree v ≤ 1
    let A₂ := Finset.univ.filter fun v => G.degree v = 2
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑A₂ : Set α)).matchingNumber + L.card := by
  intro L A₂
  exact odd_cycle_bound_aux G h A₂ fun _ _ _ ha _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩

open scoped Classical in
/-- **WOWII Conjecture 392e for finite graphs with pairwise edge-disjoint odd cycles** with `1 ≤ G.minDegree`. -/
theorem OddCyclesEdgeDisjoint.kDominationNumber_two_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcactus : G.OddCyclesEdgeDisjoint) (hδ : 1 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  intro Ad A2 N
  have ht : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b = 2 → a ∈ N A2 := by
    intro a b hab _ hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hab.symm⟩
  refine (odd_cycle_bound_aux G hcactus (N A2) ht).trans (add_le_add le_rfl ?_)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  have hv1 := (Finset.mem_filter.mp hv).2
  have hv2 := G.minDegree_le_degree v
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

open scoped Classical in
/-- **WOWII Conjecture 392e for all finite cactus graphs** with `1 ≤ G.minDegree`. -/
theorem IsCactus.kDominationNumber_two_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hcactus : G.IsCactus) (hδ : 1 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  exact hcactus.oddCyclesEdgeDisjoint.kDominationNumber_two_le G hδ

open scoped Classical in
/-- **WOWII Conjecture 392e for all finite bipartite graphs** with `1 ≤ G.minDegree`. -/
theorem IsBipartite.kDominationNumber_two_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (hδ : 1 ≤ G.minDegree) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  intro Ad A2 N
  obtain ⟨C, M, hC_cov, hM_match, hC_le_M⟩ :=
    hbip.exists_isVertexCover_card_le_matching G
  have hC_cov_res : (G.deleteEdges ((∅ ∪ ∅ : Finset (Sym2 α)) : Set (Sym2 α))).IsVertexCover (C : Set α) := by
    simpa using hC_cov
  have hsurv : ∀ v : α, 2 ≤ G.degree v → v ∉ C → v ∉ (∅ : Finset α) →
      2 ≤ (G.deleteEdges ((∅ : Finset (Sym2 α)) : Set (Sym2 α))).degree v := by
    intro v hv _ _
    have hdeg_eq : (G.deleteEdges ((∅ : Finset (Sym2 α)) : Set (Sym2 α))).degree v = G.degree v := by
      simp [← card_neighborFinset_eq_degree, neighborFinset_def]
    omega
  have hdom := kDominationNumber_two_le_of_edgeExcision G hδ ∅ ∅ C ∅ hC_cov_res (by simp) hsurv
  have hC_le_G : (C.card : ℝ) ≤ G.matchingNumber :=
    (Nat.cast_le (α := ℝ).mpr hC_le_M).trans (card_le_matchingNumber G hM_match)
  have hNA2_nonneg : 0 ≤ (G.induce (↑(N A2) : Set α)).matchingNumber := by
    have hbot : (⊥ : Subgraph (G.induce (↑(N A2) : Set α))).IsMatching := fun v hv => by simp at hv
    have := card_le_matchingNumber (G.induce (↑(N A2) : Set α)) hbot
    simpa using this
  have hdom' : G.kDominationNumber 2 ≤ C.card + Ad.card := by
    dsimp only at hdom
    simpa [Finset.card_empty] using hdom
  have hdom_real : (G.kDominationNumber 2 : ℝ) ≤ (C.card : ℝ) + (Ad.card : ℝ) := by
    exact_mod_cast hdom'
  calc (G.kDominationNumber 2 : ℝ)
      ≤ (C.card : ℝ) + (Ad.card : ℝ) := hdom_real
    _ = (C.card : ℝ) + 0 + (Ad.card : ℝ) := by ring
    _ ≤ G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + (Ad.card : ℝ) :=
        add_le_add (add_le_add hC_le_G hNA2_nonneg) le_rfl

/-- **WOWII Conjecture 392e for all finite trees** on at least `2` vertices. -/
theorem IsTree.kDominationNumber_two_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 1 < Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hδ : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact hT.connected.preconnected.degree_pos_of_nontrivial v
  exact hT.isBipartite.kDominationNumber_two_le G hδ

/-- **WOWII Conjecture 392e for all finite connected graphs with at most `|V|` edges**
(trees and connected unicyclic graphs) on at least `2` vertices. -/
theorem Connected.kDominationNumber_two_le_of_card_edgeFinset_le (G : SimpleGraph α)
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 1 < Fintype.card α)
    (hm : G.edgeFinset.card ≤ Fintype.card α) :
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hδ : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact hconn.preconnected.degree_pos_of_nontrivial v
  exact (hconn.isCactus_of_card_edgeFinset_le G hm).kDominationNumber_two_le G hδ

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture392e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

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
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hδ : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact h.preconnected.degree_pos_of_nontrivial v
  exact hbip.kDominationNumber_two_le G hδ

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
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card :=
  hT.kDominationNumber_two_le G (by omega)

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
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card :=
  h.kDominationNumber_two_le_of_card_edgeFinset_le G (by omega) hm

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
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hδ : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact h.preconnected.degree_pos_of_nontrivial v
  exact hcactus.kDominationNumber_two_le G hδ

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
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hδ : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact h.preconnected.degree_pos_of_nontrivial v
  exact hodd.kDominationNumber_two_le G hδ

end WrittenOnTheWallII.GraphConjecture392e

namespace WrittenOnTheWallII.GraphConjecture395a

open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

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
  intro f M Ad A2 N
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlow : ∀ v, G.degree v ≤ 1 → v ∈ Ad := by
    intro v hv
    have hmin : 1 ≤ G.minDegree := by
      obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
      rw [hx]
      exact h.preconnected.degree_pos_of_nontrivial x
    have hv' := G.minDegree_le_degree v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have ht : ∀ a b, G.Adj a b → G.degree a = 2 → G.degree b = 2 → a ∈ N A2 := by
    intro a b hab _ hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hab.symm⟩
  have hmode : Ad.card ≤ M.card := by
    obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image (fun v => f (G.degree v)) Finset.univ_nonempty
    let R := Finset.univ.filter fun v => f (G.degree v) = f (G.degree x)
    have hr : R.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨y, hy, hmin⟩ := R.exists_min_image (fun v => G.degree v) hr
    have hy' : f (G.degree y) = f (G.degree x) := (Finset.mem_filter.mp hy).2
    obtain ⟨z, hz⟩ := G.exists_minimal_degree_vertex
    have had : Ad.card ≤ f (G.degree y) := by
      change f G.minDegree ≤ f (G.degree y)
      rw [hz, hy']
      exact hx z (Finset.mem_univ _)
    refine had.trans (Finset.card_le_card ?_)
    intro v hv
    have hv' : G.degree v = G.degree y := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩
    rw [hv', hy']
    exact ⟨hx u (Finset.mem_univ _), fun he => hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
  exact (hodd.two_domination_prepaid G Ad (N A2) hlow ht).trans
    (add_le_add (add_le_add (Nat.cast_le.mpr hmode) le_rfl) le_rfl)

end WrittenOnTheWallII.GraphConjecture395a
