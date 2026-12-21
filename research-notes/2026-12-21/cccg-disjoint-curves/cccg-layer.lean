import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Closure
import Mathlib.Tactic

open Set

namespace CCCGNestedLayers

/-- A finite nonempty inclusion chain has a greatest member. -/
theorem finite_chain_top {ι X : Type*} [DecidableEq ι] (T : Finset ι) (region : ι → Set X)
    (hne : T.Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, region u ⊆ region v ∨ region v ⊆ region u) :
    ∃ u ∈ T, ∀ v ∈ T, region v ⊆ region u := by
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨u, hu, hmax⟩ := ih hT (fun v hv w hw =>
        hchain v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw))
      have hu' : u ∈ insert a T := Finset.mem_insert_of_mem hu
      rcases hchain a (Finset.mem_insert_self a T) u hu' with h | h
      · refine ⟨u, hu', ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact h
        · exact hmax v hv
      · refine ⟨a, Finset.mem_insert_self a T, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Subset.rfl
        · exact (hmax v hv).trans h
    · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst T
      refine ⟨a, by simp, ?_⟩
      intro v hv
      have he : v = a := by simpa using hv
      subst v
      exact Subset.rfl

theorem one_layer_contained {ι X : Type*} [DecidableEq ι] (T : Finset ι)
    (region boundary : ι → Set X) (L : Set X) (hL : L.Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, region u ⊆ region v ∨ region v ⊆ region u)
    (hboundary : ∀ u ∈ T, boundary u ⊆ region u)
    (hcover : ∀ x ∈ L, ∃ u ∈ T, x ∈ boundary u) :
    ∃ u ∈ T, L ⊆ region u := by
  have hne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hL
    obtain ⟨u,hu,_⟩ := hcover x hx
    exact ⟨u,hu⟩
  obtain ⟨u,hu,hmax⟩ := finite_chain_top T region hne hchain
  refine ⟨u,hu,?_⟩
  intro x hx
  obtain ⟨v,hv,hxv⟩ := hcover x hx
  exact hmax v hv (hboundary v hv hxv)

/-- Each earlier layer exhausts one region, which cannot cover any later vertex. -/
theorem layer_count_le {ι X : Type*} [DecidableEq ι] (n : ℕ) (T : Finset ι)
    (region boundary : ι → Set X) (layer : Fin n → Set X)
    (hne : ∀ i, (layer i).Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, region u ⊆ region v ∨ region v ⊆ region u)
    (hboundary : ∀ u ∈ T, boundary u ⊆ region u)
    (hcover : ∀ i, ∀ x ∈ layer i, ∃ u ∈ T, x ∈ boundary u)
    (hforbid : ∀ i j, i < j → ∀ u ∈ T, layer i ⊆ region u →
      Disjoint (layer j) (boundary u)) : n ≤ T.card := by
  induction n generalizing T with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨u,hu,hcontains⟩ := one_layer_contained T region boundary (layer 0) (hne 0)
      hchain hboundary (hcover 0)
    have hnext : n ≤ (T.erase u).card := by
      apply ih (T.erase u) (fun i => layer i.succ)
      · intro i
        exact hne i.succ
      · intro p hp q hq
        exact hchain p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
      · intro p hp
        exact hboundary p (Finset.mem_of_mem_erase hp)
      · intro i x hx
        obtain ⟨p,hp,hm⟩ := hcover i.succ x hx
        have hpne : p ≠ u := by
          intro hp_eq
          have hmu : x ∈ boundary u := hp_eq ▸ hm
          have hh : (0:Fin (n+1)) < i.succ := by exact Fin.succ_pos _
          exact (Set.disjoint_left.mp (hforbid 0 i.succ hh u hu hcontains)) hx hmu
        exact ⟨p,Finset.mem_erase.mpr ⟨hpne,hp⟩,hm⟩
      · intro i j hij p hp hj
        exact hforbid i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
          p (Finset.mem_of_mem_erase hp) hj
    exact (Nat.succ_le_succ hnext).trans_eq (Finset.card_erase_add_one hu)

theorem no_k_cover_of_kplusone {ι X : Type*} [DecidableEq ι] (k : ℕ) (T : Finset ι)
    (hcard : T.card ≤ k) (region boundary : ι → Set X) (layer : Fin (k+1) → Set X)
    (hne : ∀ i, (layer i).Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, region u ⊆ region v ∨ region v ⊆ region u)
    (hboundary : ∀ u ∈ T, boundary u ⊆ region u)
    (hforbid : ∀ i j, i < j → ∀ u ∈ T, layer i ⊆ region u →
      Disjoint (layer j) (boundary u)) :
    ¬ (∀ i, ∀ x ∈ layer i, ∃ u ∈ T, x ∈ boundary u) := by
  intro hcover
  have h := layer_count_le (k+1) T region boundary layer hne hchain hboundary hcover hforbid
  omega

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem nested_hull_transfers_interior (L M C : Set E) (hc : Convex ℝ C) (hL : L ⊆ C)
    (hm : M ⊆ interior (convexHull ℝ L)) : M ⊆ interior C :=
  hm.trans (interior_mono (convexHull_min hL hc))

theorem nested_hull_avoids_frontier (L M C : Set E) (hc : Convex ℝ C) (hL : L ⊆ C)
    (hm : M ⊆ interior (convexHull ℝ L)) : Disjoint M (frontier C) :=
  disjoint_interior_frontier.mono_left (nested_hull_transfers_interior L M C hc hL hm)

theorem convex_closed_layer_count {ι : Type*} [DecidableEq ι] (n : ℕ) (T : Finset ι)
    (region : ι → Set E) (layer : Fin n → Set E)
    (hne : ∀ i, (layer i).Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, region u ⊆ region v ∨ region v ⊆ region u)
    (hclosed : ∀ u ∈ T, IsClosed (region u))
    (hconvex : ∀ u ∈ T, Convex ℝ (region u))
    (hcover : ∀ i, ∀ x ∈ layer i, ∃ u ∈ T, x ∈ frontier (region u))
    (hnest : ∀ i j, i < j → layer j ⊆ interior (convexHull ℝ (layer i))) :
    n ≤ T.card := by
  apply layer_count_le n T region (fun u => frontier (region u)) layer hne hchain
  · intro u hu
    exact (hclosed u hu).frontier_subset
  · exact hcover
  · intro i j hij u hu hL
    exact nested_hull_avoids_frontier _ _ _ (hconvex u hu) hL (hnest i j hij)

/-- Adjacent strict nesting suffices to exclude all later layers. -/
theorem deeper_from_adjacent (L : ℕ → Set E)
    (hstep : ∀ i, L (i+1) ⊆ interior (convexHull ℝ (L i)))
    (i j : ℕ) (hij : i < j) : L j ⊆ interior (convexHull ℝ (L i)) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hij)
  subst j
  clear hij
  induction d with
  | zero => simpa using hstep i
  | succ d ih =>
    exact nested_hull_transfers_interior _ _ _ (convex_convexHull ℝ _)
      (ih.trans interior_subset) (hstep (i+1+d))


/-- Moving vertices a strict fraction towards a point in the hull interior puts them inside. -/
theorem homothetic_layer_into_interior [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    (L : Set E) (p : E) (t : ℝ)
    (hp : p ∈ interior (convexHull ℝ L)) (ht : 0 ≤ t) (ht₁ : t < 1) :
    (fun x : E => t • x + (1-t) • p) '' L ⊆ interior (convexHull ℝ L) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (convex_convexHull ℝ L).combo_self_interior_mem_interior
    (subset_convexHull ℝ L hx) hp ht (sub_pos.mpr ht₁) (by ring)

theorem adjacent_convex_closed_layer_count {ι : Type*} [DecidableEq ι]
    (n : ℕ) (T : Finset ι) (region : ι → Set E) (L : ℕ → Set E)
    (hne : ∀ i < n, (L i).Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, region u ⊆ region v ∨ region v ⊆ region u)
    (hclosed : ∀ u ∈ T, IsClosed (region u))
    (hconvex : ∀ u ∈ T, Convex ℝ (region u))
    (hcover : ∀ i < n, ∀ x ∈ L i, ∃ u ∈ T, x ∈ frontier (region u))
    (hstep : ∀ i, L (i+1) ⊆ interior (convexHull ℝ (L i))) :
    n ≤ T.card := by
  apply convex_closed_layer_count n T region (fun i => L i.val)
  · intro i
    exact hne i.val i.isLt
  · exact hchain
  · exact hclosed
  · exact hconvex
  · intro i
    exact hcover i.val i.isLt
  · intro i j hij
    exact deeper_from_adjacent L hstep i.val j.val hij

end Convex

#print axioms finite_chain_top
#print axioms one_layer_contained
#print axioms layer_count_le
#print axioms no_k_cover_of_kplusone
#print axioms nested_hull_transfers_interior
#print axioms nested_hull_avoids_frontier
#print axioms convex_closed_layer_count
#print axioms deeper_from_adjacent
#print axioms homothetic_layer_into_interior
#print axioms adjacent_convex_closed_layer_count

end CCCGNestedLayers
