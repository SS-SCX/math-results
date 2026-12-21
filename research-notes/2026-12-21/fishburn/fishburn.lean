import Mathlib.Analysis.Complex.Basic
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
