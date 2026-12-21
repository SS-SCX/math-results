import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace FishburnCircular
noncomputable section

local instance : DecidableEq ℂ := Classical.decEq _
local instance : DecidableEq ℝ := Classical.decEq _

def dot (p z : ℂ) : ℝ := p.re * z.re + p.im * z.im
def cross (p z : ℂ) : ℝ := p.re * z.im - p.im * z.re

theorem dot_sub (p z w : ℂ) : dot p (z - w) = dot p z - dot p w := by
  simp [dot, Complex.sub_re, Complex.sub_im]
  ring

theorem cross_sub (p z w : ℂ) : cross p (z - w) = cross p z - cross p w := by
  simp [cross, Complex.sub_re, Complex.sub_im]
  ring

theorem dot_ofReal_mul (p z : ℂ) (r : ℝ) : dot p ((r : ℂ) * z) = r * dot p z := by
  simp [dot, Complex.mul_re, Complex.mul_im]
  ring

theorem cross_ofReal_mul (p z : ℂ) (r : ℝ) : cross p ((r : ℂ) * z) = r * cross p z := by
  simp [cross, Complex.mul_re, Complex.mul_im]
  ring

theorem dot_self (p : ℂ) : dot p p = Complex.normSq p := rfl

theorem cross_self (p : ℂ) : cross p p = 0 := by unfold cross; ring

theorem dot_cross_sq (p z : ℂ) :
    dot p z ^ 2 + cross p z ^ 2 = Complex.normSq p * Complex.normSq z := by
  simp only [dot, cross, Complex.normSq_apply]
  ring

theorem eq_of_same_projections {p z w : ℂ} (hp : p ≠ 0)
    (hd : dot p z = dot p w) (hc : cross p z = cross p w) : z = w := by
  have hh := dot_cross_sq p (z - w)
  rw [dot_sub, cross_sub, hd, hc, sub_self, sub_self] at hh
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hh
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((mul_eq_zero.mp hh.symm).resolve_left (mt Complex.normSq_eq_zero.mp hp)))

def reflect (p z : ℂ) : ℂ :=
  ((2 * dot p z / Complex.normSq p : ℝ) : ℂ) * p - z

theorem reflect_dot {p : ℂ} (hp : p ≠ 0) (z : ℂ) : dot p (reflect p z) = dot p z := by
  unfold reflect
  rw [dot_sub, dot_ofReal_mul, dot_self, div_mul_cancel₀ _ (mt Complex.normSq_eq_zero.mp hp)]
  ring

theorem reflect_cross (p z : ℂ) : cross p (reflect p z) = -cross p z := by
  rw [reflect, cross_sub, cross_ofReal_mul, cross_self, mul_zero, zero_sub]

theorem reflect_normSq {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    Complex.normSq (reflect p z) = Complex.normSq z := by
  have h := dot_cross_sq p (reflect p z)
  rw [reflect_dot hp, reflect_cross, neg_sq, dot_cross_sq] at h
  exact (mul_left_cancel₀ (mt Complex.normSq_eq_zero.mp hp) h).symm

theorem reflect_involutive {p : ℂ} (hp : p ≠ 0) (z : ℂ) : reflect p (reflect p z) = z := by
  apply eq_of_same_projections hp
  · simp only [reflect_dot hp]
  · simp only [reflect_cross, neg_neg]

theorem dist_sq_expand (z p : ℂ) :
    dist z p ^ 2 = Complex.normSq z + Complex.normSq p - 2 * dot p z := by
  rw [dist_eq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, dot, Complex.sub_re, Complex.sub_im]
  ring

theorem same_circle_equal_distance_iff {p z w : ℂ} (hp : p ≠ 0)
    (hc : Complex.normSq z = Complex.normSq w) :
    dist z p = dist w p ↔ z = w ∨ z = reflect p w := by
  constructor
  · intro he
    have h2 := congrArg (fun t : ℝ => t ^ 2) he
    change dist z p ^ 2 = dist w p ^ 2 at h2
    rw [dist_sq_expand, dist_sq_expand, hc] at h2
    have hd : dot p z = dot p w := by linarith
    have hh := dot_cross_sq p z
    rw [hc, hd, ← dot_cross_sq] at hh
    have hs : cross p z ^ 2 = cross p w ^ 2 := by linarith
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hs' | hs'
    · exact Or.inl (eq_of_same_projections hp hd hs')
    · exact Or.inr (eq_of_same_projections hp (by rwa [reflect_dot hp])
        (by rwa [reflect_cross]))
  · rintro (rfl | rfl)
    · rfl
    · have h : dist (reflect p w) p ^ 2 = dist w p ^ 2 := by
        rw [dist_sq_expand, dist_sq_expand, reflect_normSq hp, reflect_dot hp]
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h' | h'
      · exact h'
      · have h0 : 0 ≤ dist (reflect p w) p := dist_nonneg
        have h1 : 0 ≤ dist w p := dist_nonneg
        linarith

theorem translated_dist_eq (z p o : ℂ) : dist (z - o) (p - o) = dist z p := by
  simp only [dist_eq_norm]
  congr 1
  abel

def distanceFiber (S : Finset ℂ) (p : ℂ) (d : ℝ) : Finset ℂ :=
  S.filter (fun z => dist z p = d)

theorem circle_fiber_card_le_two (S : Finset ℂ) (o p : ℂ) (R d : ℝ) (hp : p ≠ o)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2) :
    (distanceFiber S p d).card ≤ 2 := by
  by_cases hF : (distanceFiber S p d).Nonempty
  · obtain ⟨q, hq⟩ := hF
    have hq' := Finset.mem_filter.mp hq
    have hIncl : distanceFiber S p d ⊆ {q, o + reflect (p - o) (q - o)} := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hN := (hS z hz'.1).trans (hS q hq'.1).symm
      have hD : dist (z - o) (p - o) = dist (q - o) (p - o) := by
        rw [translated_dist_eq, translated_dist_eq, hz'.2, hq'.2]
      rcases (same_circle_equal_distance_iff (sub_ne_zero.mpr hp) hN).1 hD with he | he
      · exact Finset.mem_insert_self _ _ |> fun hh => (sub_left_inj.mp he) ▸ hh
      · have he' : z = o + reflect (p - o) (q - o) := by linear_combination he
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he')
    exact (Finset.card_le_card hIncl).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    norm_num

theorem circle_card_le_twice_distinct (S : Finset ℂ) (o p : ℂ) (R : ℝ) (hp : p ≠ o)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2) :
    S.card ≤ 2 * (S.image (fun z => dist z p)).card := by
  exact Finset.card_le_mul_card_image S 2 fun d _ => circle_fiber_card_le_two S o p R d hp hS

def pinnedCount (V : Finset ℂ) (p : ℂ) : ℕ :=
  ((V.erase p).image (fun z => dist z p)).card

theorem pinnedCount_mono {S V : Finset ℂ} (h : S ⊆ V) (p : ℂ) :
    pinnedCount S p ≤ pinnedCount V p := by
  exact Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset_erase _ h))

theorem circle_old_pin_bound (S : Finset ℂ) (o p : ℂ) (R : ℝ) (hR : 0 < R) (hp : p ∈ S)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2) :
    S.card - 1 ≤ 2 * pinnedCount S p := by
  have hpo : p ≠ o := by
    intro he
    have cov := hS p hp
    rw [he, sub_self, Complex.normSq_zero] at cov
    exact (pow_pos hR _).ne cov
  have h := circle_card_le_twice_distinct (S.erase p) o p R hpo
    (fun z hz => hS z (Finset.mem_of_mem_erase hz))
  simpa [pinnedCount, Finset.card_erase_of_mem hp] using h

theorem one_circular_exception_even (S : Finset ℂ) (x o : ℂ) (R : ℝ) (h : ℕ)
    (hS_card : S.card = 2 * h) (hR : 0 < R) (hx : x ∉ S) (hxo : x ≠ o)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2) :
    (S.card + 1).choose 2 ≤ ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  have hOld (p : ℂ) (hp : p ∈ S) : h ≤ pinnedCount (insert x S) p := by
    have hbound := circle_old_pin_bound S o p R hR hp hS
    have hm := pinnedCount_mono (Finset.subset_insert x S) p
    omega
  have hNew : h ≤ pinnedCount (insert x S) x := by
    have hh := circle_card_le_twice_distinct S o x R hxo hS
    rw [pinnedCount, Finset.erase_insert hx]
    omega
  have hSum : S.card * h ≤ ∑ p ∈ S, pinnedCount (insert x S) p := by
    simpa using Finset.sum_le_sum (fun p hp => hOld p hp)
  have hChoose : (S.card + 1).choose 2 = S.card * h + h := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, hS_card]
    rw [show (2 * h + 1) * (2 * h) = (2 * h * h + h) * 2 by ring]
    omega
  rw [Finset.sum_insert hx, hChoose]
  omega

def slope (b z : ℂ) : ℝ := cross b z / dot b z

theorem basis_cross (b p q : ℂ) :
    dot b p * cross b q - cross b p * dot b q = Complex.normSq b * cross p q := by
  simp only [dot, cross, Complex.normSq_apply]
  ring

theorem normSq_pos_of_dot_pos {b z : ℂ} (h : 0 < dot b z) : 0 < Complex.normSq b := by
  apply lt_of_le_of_ne (Complex.normSq_nonneg b)
  intro hz
  rw [Complex.normSq_eq_zero.mp hz.symm] at h
  simp [dot] at h

theorem slope_lt_iff {b p q : ℂ} (hp : 0 < dot b p) (hq : 0 < dot b q) :
    slope b p < slope b q ↔ 0 < cross p q := by
  rw [slope, slope, div_lt_div_iff₀ hp hq]
  have hh := basis_cross b p q
  have hb := normSq_pos_of_dot_pos hp
  constructor
  · intro h
    exact pos_of_mul_pos_right (show 0 < Complex.normSq b * cross p q by linarith) hb.le
  · intro h
    have h' := mul_pos hb h
    linarith

theorem slope_eq_implies_eq {b p q : ℂ} (hp : 0 < dot b p) (hq : 0 < dot b q)
    (hN : Complex.normSq p = Complex.normSq q) (hEq : slope b p = slope b q) : p = q := by
  have hd (z : ℂ) (hz : 0 < dot b z) : cross b z = slope b z * dot b z := by
    rw [slope, div_mul_cancel₀ _ hz.ne']
  have hA := dot_cross_sq b p
  have hB := dot_cross_sq b q
  rw [hd p hp, hEq, hN] at hA
  rw [hd q hq] at hB
  have hre : (dot b p ^ 2 - dot b q ^ 2) * (1 + slope b q ^ 2) = 0 := by
    linear_combination hA - hB
  have hprod := (mul_eq_zero.mp hre).resolve_right (by positivity)
  have hDp : dot b p ^ 2 = dot b q ^ 2 := sub_eq_zero.mp hprod
  have hD : dot b p = dot b q := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hDp with he | he
    · exact he
    · linarith
  apply eq_of_same_projections (p := b) (mt Complex.normSq_eq_zero.mpr (normSq_pos_of_dot_pos hp).ne') hD
  rw [hd p hp, hd q hq, hEq, hD]

theorem cross_anti (p q : ℂ) : cross p q = -cross q p := by
  simp only [cross]
  ring

def before (S : Finset ℂ) (b o p : ℂ) : Finset ℂ :=
  S.filter (fun z => slope b (z - o) < slope b (p - o))

def after (S : Finset ℂ) (b o p : ℂ) : Finset ℂ :=
  S.filter (fun z => slope b (p - o) < slope b (z - o))

theorem before_after_partition (S : Finset ℂ) (b o p : ℂ) (R : ℝ) (hp : p ∈ S)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (hHalf : ∀ z ∈ S, 0 < dot b (z - o)) :
    (before S b o p).card + (after S b o p).card = S.card - 1 := by
  have hDis : Disjoint (before S b o p) (after S b o p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact lt_asymm (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2
  have hUnion : before S b o p ∪ after S b o p = S.erase p := by
    ext z
    simp only [before, after, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hz, hLt⟩ | ⟨hz, hGt⟩)
      · exact ⟨fun he => by subst z; exact lt_irrefl _ hLt, hz⟩
      · exact ⟨fun he => by subst z; exact lt_irrefl _ hGt, hz⟩
    · rintro ⟨hn, hz⟩
      rcases lt_trichotomy (slope b (z - o)) (slope b (p - o)) with he | he | he
      · exact Or.inl ⟨hz, he⟩
      · have he' := slope_eq_implies_eq (hHalf z hz) (hHalf p hp)
          ((hS z hz).trans (hS p hp).symm) he
        exact (hn (sub_left_inj.mp he')).elim
      · exact Or.inr ⟨hz, he⟩
  rw [← Finset.card_union_of_disjoint hDis, hUnion, Finset.card_erase_of_mem hp]

theorem side_pin_count (S T : Finset ℂ) (o p : ℂ) (R : ℝ) (hpo : p ≠ o)
    (hT : T ⊆ S.erase p) (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (hSide : (∀ z ∈ T, 0 < cross (p - o) (z - o)) ∨
             (∀ z ∈ T, cross (p - o) (z - o) < 0)) :
    T.card ≤ pinnedCount S p := by
  have hInj : Set.InjOn (fun z => dist z p) T := by
    intro z hz w hw hEq
    have hD : dist (z - o) (p - o) = dist (w - o) (p - o) := by
      rwa [translated_dist_eq, translated_dist_eq]
    have hN := (hS z (Finset.mem_of_mem_erase (hT hz))).trans
      (hS w (Finset.mem_of_mem_erase (hT hw))).symm
    rcases (same_circle_equal_distance_iff (sub_ne_zero.mpr hpo) hN).1 hD with he | he
    · exact sub_left_inj.mp he
    · have hCross := congrArg (cross (p - o)) he
      rw [reflect_cross] at hCross
      rcases hSide with h | h
      · exact (by linarith [h z hz, h w hw] : False).elim
      · exact (by linarith [h z hz, h w hw] : False).elim
  rw [← Finset.card_image_of_injOn hInj]
  exact Finset.card_le_card (Finset.image_subset_image hT)

theorem before_after_pin_bounds (S : Finset ℂ) (b o p : ℂ) (R : ℝ) (hp : p ∈ S)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (hHalf : ∀ z ∈ S, 0 < dot b (z - o)) :
    (before S b o p).card ≤ pinnedCount S p ∧ (after S b o p).card ≤ pinnedCount S p := by
  have hpo : p ≠ o := by
    intro he
    have hb := hHalf p hp
    simp [he, dot] at hb
  constructor
  · refine side_pin_count S (before S b o p) o p R hpo ?_ hS ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨fun he => by subst z; exact lt_irrefl _ hz'.2, hz'.1⟩
    · right
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hh := (slope_lt_iff (hHalf z hz'.1) (hHalf p hp)).1 hz'.2
      rw [cross_anti]
      exact neg_lt_zero.mpr hh
  · refine side_pin_count S (after S b o p) o p R hpo ?_ hS ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨fun he => by subst z; exact lt_irrefl _ hz'.2, hz'.1⟩
    · left
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      exact (slope_lt_iff (hHalf p hp) (hHalf z hz'.1)).1 hz'.2

theorem before_rank_strict (S : Finset ℂ) (b o p q : ℂ) (hp : p ∈ S)
    (h : slope b (p - o) < slope b (q - o)) :
    (before S b o p).card < (before S b o q).card := by
  have hSub : insert p (before S b o p) ⊆ before S b o q := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      exact Finset.mem_filter.mpr ⟨hp, h⟩
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans h⟩
  have hc := Finset.card_le_card hSub
  have hnp : p ∉ before S b o p := fun hm => lt_irrefl _ (Finset.mem_filter.mp hm).2
  rw [Finset.card_insert_of_not_mem hnp] at hc
  exact hc

theorem before_rank_injOn (S : Finset ℂ) (b o : ℂ) (R : ℝ)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (hHalf : ∀ z ∈ S, 0 < dot b (z - o)) :
    Set.InjOn (fun p => (before S b o p).card) S := by
  intro p hp q hq h
  change (before S b o p).card = (before S b o q).card at h
  rcases lt_trichotomy (slope b (p - o)) (slope b (q - o)) with he | he | he
  · exact ((before_rank_strict S b o p q hp he).ne h).elim
  · exact sub_left_inj.mp
      (slope_eq_implies_eq (hHalf p hp) (hHalf q hq) ((hS p hp).trans (hS q hq).symm) he)
  · exact ((before_rank_strict S b o q p hq he).ne h.symm).elim

def deficient (S : Finset ℂ) (h : ℕ) : Finset ℂ :=
  S.filter (fun p => pinnedCount S p ≤ h)

theorem deficient_card (S : Finset ℂ) (b o : ℂ) (R : ℝ) (h : ℕ)
    (hm : S.card = 2 * h ∨ S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (hHalf : ∀ z ∈ S, 0 < dot b (z - o)) :
    (deficient S h).card ≤ (if S.card = 2 * h then 2 else 1) := by
  let B := (deficient S h).image (fun p => (before S b o p).card)
  have hB : B.card = (deficient S h).card := Finset.card_image_of_injOn
    ((before_rank_injOn S b o R hS hHalf).mono (Finset.filter_subset _ _))
  have hEach (p : ℂ) (hp : p ∈ deficient S h) :
      (before S b o p).card + (after S b o p).card = S.card - 1 ∧
      (before S b o p).card ≤ h ∧ (after S b o p).card ≤ h := by
    have hp' := Finset.mem_filter.mp hp
    have hh := before_after_pin_bounds S b o p R hp'.1 hS hHalf
    exact ⟨before_after_partition S b o p R hp'.1 hS hHalf,
      hh.1.trans hp'.2, hh.2.trans hp'.2⟩
  rw [← hB]
  split_ifs with he
  · have hb : B ⊆ {h - 1, h} := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨h1, h2, h3⟩ := hEach p hp
      exact Finset.mem_insert.mpr (by
        simp only [Finset.mem_singleton]
        omega)
    exact (Finset.card_le_card hb).trans Finset.card_le_two
  · have hb : B ⊆ {h} := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨h1, h2, h3⟩ := hEach p hp
      exact Finset.mem_singleton.mpr (by omega)
    exact (Finset.card_le_card hb).trans (Finset.card_singleton h).le

theorem centered_exception_of_open_halfplane (S : Finset ℂ) (b o : ℂ) (R : ℝ)
    (hR : 0 < R) (hSize : 2 ≤ S.card)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (hHalf : ∀ z ∈ S, 0 < dot b (z - o)) :
    (S.card + 1).choose 2 ≤ ∑ p ∈ insert o S, pinnedCount (insert o S) p := by
  let h := S.card / 2
  have hm : S.card = 2 * h ∨ S.card = 2 * h + 1 := by dsimp [h]; omega
  have ho : o ∉ S := by
    intro hm
    have hk := hHalf o hm
    simp [dot] at hk
  have hOne : 1 ≤ pinnedCount (insert o S) o := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [pinnedCount, Finset.erase_insert ho]
    exact Finset.card_pos.mpr ⟨dist p o, Finset.mem_image_of_mem _ hp⟩
  have hPin (p : ℂ) (hp : p ∈ S) : h ≤ pinnedCount S p := by
    have hb := circle_old_pin_bound S o p R hR hp hS
    omega
  have hBudgetEach (p : ℂ) (hp : p ∈ S) :
      h + 1 ≤ pinnedCount S p + (if p ∈ deficient S h then 1 else 0) := by
    have hb := hPin p hp
    split_ifs with he
    · omega
    · have hh : ¬pinnedCount S p ≤ h := fun hv => he (Finset.mem_filter.mpr ⟨hp, hv⟩)
      omega
  have hIndicators : (∑ p ∈ S, if p ∈ deficient S h then (1 : ℕ) else 0) =
      (deficient S h).card := by
    have hh : S.filter (· ∈ deficient S h) = deficient S h := by
      ext p
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp fun hp => (Finset.mem_filter.mp hp).1
    rw [← Finset.sum_filter, hh]
    simp
  have hSum := Finset.sum_le_sum (fun p hp => hBudgetEach p hp)
  simp only [Finset.sum_add_distrib, hIndicators, Finset.sum_const, nsmul_eq_mul, mul_one] at hSum
  have hTransport : ∑ p ∈ S, pinnedCount S p ≤ ∑ p ∈ S, pinnedCount (insert o S) p :=
    Finset.sum_le_sum (fun p _ => pinnedCount_mono (Finset.subset_insert o S) p)
  have hD := deficient_card S b o R h hm hS hHalf
  rw [Finset.sum_insert ho]
  rcases hm with hEven | hOdd
  · rw [if_pos hEven] at hD
    have hEq : (S.card + 1).choose 2 = S.card * h + h := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, hEven]
      rw [show (2 * h + 1) * (2 * h) = (2 * h * h + h) * 2 by ring]
      omega
    rw [hEq]
    have hb1 : h ≤ S.card - 1 := by omega
    have hbaux (u m t bad count extra total : ℕ) (hmp : 1 ≤ m) (ht : t ≤ m - 1)
        (he : 1 ≤ extra) (hd : bad ≤ 2) (hs : u + m ≤ count + bad)
        (hc : count ≤ total) : u + t ≤ extra + total := by omega
    exact hbaux (S.card * h) S.card h _ _ _ _ (by omega) hb1 hOne hD hSum hTransport
  · rw [if_neg (by omega : S.card ≠ 2 * h)] at hD
    have hEq : (S.card + 1).choose 2 = S.card * (h + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, hOdd]
      rw [show (2 * h + 1 + 1) * (2 * h + 1) = ((2 * h + 1) * (h + 1)) * 2 by ring]
      omega
    rw [hEq, Nat.mul_succ]
    have hbaux (v bad count extra total : ℕ) (he : 1 ≤ extra)
        (hd : bad ≤ 1) (hs : v ≤ count + bad) (hc : count ≤ total) :
        v ≤ extra + total := by omega
    exact hbaux (S.card * h + S.card) _ _ _ _ hOne hD hSum hTransport

theorem continuous_linear_eq_dot (l : ℂ →L[ℝ] ℝ) (z : ℂ) :
    l z = dot ⟨l 1, l Complex.I⟩ z := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;>
      simp [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  calc
    _ = l (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg l hz.symm
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      simp [dot, mul_comm, smul_eq_mul]

theorem centered_exception_outside_convexHull (S : Finset ℂ) (o : ℂ) (R : ℝ)
    (hR : 0 < R) (hSize : 2 ≤ S.card)
    (hS : ∀ z ∈ S, Complex.normSq (z - o) = R ^ 2)
    (ho : o ∉ convexHull ℝ (S : Set ℂ)) :
    (S.card + 1).choose 2 ≤ ∑ p ∈ insert o S, pinnedCount (insert o S) p := by
  obtain ⟨l, u, hlo, hlu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (S : Set ℂ)) (S.finite_toSet.isClosed_convexHull) ho
  apply centered_exception_of_open_halfplane S ⟨l 1, l Complex.I⟩ o R hR hSize hS
  intro z hz
  rw [← continuous_linear_eq_dot l (z - o), map_sub]
  exact sub_pos.mpr (hlo.trans (hlu z (subset_convexHull ℝ (S : Set ℂ) hz)))

end
end FishburnCircular

#print axioms FishburnCircular.dot_cross_sq
#print axioms FishburnCircular.eq_of_same_projections
#print axioms FishburnCircular.reflect_dot
#print axioms FishburnCircular.reflect_cross
#print axioms FishburnCircular.reflect_normSq
#print axioms FishburnCircular.reflect_involutive
#print axioms FishburnCircular.same_circle_equal_distance_iff
#print axioms FishburnCircular.circle_fiber_card_le_two
#print axioms FishburnCircular.circle_card_le_twice_distinct
#print axioms FishburnCircular.circle_old_pin_bound
#print axioms FishburnCircular.one_circular_exception_even
#print axioms FishburnCircular.basis_cross
#print axioms FishburnCircular.slope_lt_iff
#print axioms FishburnCircular.slope_eq_implies_eq
#print axioms FishburnCircular.before_after_partition
#print axioms FishburnCircular.side_pin_count
#print axioms FishburnCircular.before_after_pin_bounds
#print axioms FishburnCircular.before_rank_injOn
#print axioms FishburnCircular.deficient_card
#print axioms FishburnCircular.centered_exception_of_open_halfplane
#print axioms FishburnCircular.continuous_linear_eq_dot
#print axioms FishburnCircular.centered_exception_outside_convexHull
