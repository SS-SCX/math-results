import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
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

section Pairs

variable {α : Type*} [DecidableEq α]

def pairOrbit (g : α → α) (a : α) : Finset α := {a, g a}

theorem card_even_of_fixed_free (S : Finset α) (g : α → α)
    (hm : ∀ z ∈ S, g z ∈ S) (hi : ∀ z ∈ S, g (g z) = z)
    (hf : ∀ z ∈ S, g z ≠ z) : Even S.card := by
  classical
  have hFib (K : Finset α) (hK : K ∈ S.image (pairOrbit g)) :
      (S.filter (fun z => pairOrbit g z = K)).card = 2 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hK
    have he : S.filter (fun w => pairOrbit g w = pairOrbit g z) = pairOrbit g z := by
      ext w
      constructor
      · intro hw
        have hh := (Finset.mem_filter.mp hw).2
        rw [← hh]
        exact Finset.mem_insert_self _ _
      · intro hw
        simp only [pairOrbit, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hz, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hm z hz, by ext v; simp [pairOrbit, hi z hz, or_comm]⟩
    rw [he]
    simp [pairOrbit, (hf z hz).symm]
  classical
  refine ⟨(S.image (pairOrbit g)).card, ?_⟩
  calc
    S.card = ∑ K ∈ S.image (pairOrbit g), (S.filter fun z => pairOrbit g z = K).card :=
      Finset.card_eq_sum_card_image _ _
    _ = ∑ _K ∈ S.image (pairOrbit g), 2 := Finset.sum_congr rfl hFib
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_two]

theorem fixed_card_same_parity (S : Finset α) (g : α → α)
    (hm : ∀ z ∈ S, g z ∈ S) (hi : ∀ z ∈ S, g (g z) = z) :
    (S.filter (fun z => g z = z)).card % 2 = S.card % 2 := by
  let T := S.filter (fun z => g z ≠ z)
  have hT (z : α) (hz : z ∈ T) : g z ∈ T := by
    have ⟨h1, h2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hm z h1, fun he => h2 (((hi z h1).symm.trans he).symm)⟩
  have hEven := card_even_of_fixed_free T g hT
    (fun z hz => hi z (Finset.mem_filter.mp hz).1)
    (fun z hz => (Finset.mem_filter.mp hz).2)
  have hCard := S.filter_card_add_filter_neg_card_eq_card (fun z => g z = z)
  change (S.filter (fun z => g z = z)).card + T.card = S.card at hCard
  obtain ⟨k, hk⟩ := hEven
  omega

end Pairs

theorem reflect_self {p : ℂ} (hp : p ≠ 0) : reflect p p = p := by
  apply eq_of_same_projections hp
  · exact reflect_dot hp p
  · simp [reflect_cross, cross_self]

theorem reflect_fixed_eq_or_neg {p z : ℂ} (hp : p ≠ 0)
    (hN : Complex.normSq z = Complex.normSq p) (hE : reflect p z = z) :
    z = p ∨ z = -p := by
  have he := congrArg (cross p) hE
  change cross p (reflect p z) = cross p z at he
  rw [reflect_cross] at he
  have hc : cross p z = 0 := by linarith
  have hD := dot_cross_sq p z
  rw [hN, hc, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ← pow_two] at hD
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hD with h | h
  · exact Or.inl (eq_of_same_projections hp (h.trans (dot_self p).symm) (hc.trans (cross_self p).symm))
  · have hdN : dot p (-p) = -(Complex.normSq p) := by
      simp [dot, Complex.normSq_apply]
      ring
    have hcN : cross p (-p) = 0 := by
      simp [cross]
      ring
    exact Or.inr (eq_of_same_projections hp (h.trans hdN.symm) (hc.trans hcN.symm))

def stable (S : Finset ℂ) (g : ℂ → ℂ) : Prop := ∀ z ∈ S, g z ∈ S

theorem stable_image_eq {S : Finset ℂ} {g : ℂ → ℂ} (h : stable S g)
    (hi : ∀ z ∈ S, g (g z) = z) : S.image g = S := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact h w hw
  · intro hz
    exact Finset.mem_image.mpr ⟨g z, h z hz, hi z hz⟩

theorem circle_reflect_fixed_card_one (S : Finset ℂ) (p : ℂ) (R : ℝ)
    (hp : p ∈ S) (hR : 0 < R) (hOdd : S.card % 2 = 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2)
    (hStable : stable S (reflect p)) :
    (S.filter (fun z => reflect p z = z)).card = 1 := by
  have hp₀ : p ≠ 0 := fun he => (pow_pos hR 2).ne (by simpa [he] using hS p hp)
  have hSub : S.filter (fun z => reflect p z = z) ⊆ {p, -p} := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have he := reflect_fixed_eq_or_neg hp₀ ((hS z hz'.1).trans (hS p hp).symm) hz'.2
    simpa using he
  have hCard := (Finset.card_le_card hSub).trans Finset.card_le_two
  have hPar := fixed_card_same_parity S (reflect p) hStable (fun z _ => reflect_involutive hp₀ z)
  rw [hOdd] at hPar
  omega

theorem odd_minimal_pin_iff_reflect (S : Finset ℂ) (p : ℂ) (R : ℝ) (h : ℕ)
    (hp : p ∈ S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    pinnedCount S p = h ↔ stable S (reflect p) := by
  have hp₀ : p ≠ 0 := fun he => (pow_pos hR 2).ne (by simpa [he] using hS p hp)
  let T := S.erase p
  let U := T.image (fun z => dist z p)
  have hTc : T.card = 2 * h := by simp [T, Finset.card_erase_of_mem hp, hm]
  have hSum : T.card = ∑ d ∈ U, (distanceFiber T p d).card :=
    Finset.card_eq_sum_card_image (fun z => dist z p) T
  have hFib d : (distanceFiber T p d).card ≤ 2 := by
    exact circle_fiber_card_le_two T 0 p R d (by simpa using hp₀)
      (fun z hz => by simpa using hS z (Finset.mem_of_mem_erase hz))
  constructor
  · intro hP
    have hU : U.card = h := hP
    have hExact (d : ℝ) (hd : d ∈ U) : (distanceFiber T p d).card = 2 := by
      by_contra he
      have hlt : (∑ d ∈ U, (distanceFiber T p d).card) < ∑ _d ∈ U, (2 : ℕ) :=
        Finset.sum_lt_sum (fun d _ => hFib d) ⟨d, hd, lt_of_le_of_ne (hFib d) he⟩
      rw [← hSum, hTc, Finset.sum_const, nsmul_eq_mul, hU, mul_comm] at hlt
      exact lt_irrefl _ hlt
    intro z hz
    by_cases he : z = p
    · simpa [he, reflect_self hp₀] using hp
    have hzT : z ∈ T := Finset.mem_erase.mpr ⟨he, hz⟩
    have hd : dist z p ∈ U := Finset.mem_image_of_mem _ hzT
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ distanceFiber T p (dist z p), w ≠ z := by
      by_contra! hh
      have hSub : distanceFiber T p (dist z p) ⊆ {z} := fun w hw => Finset.mem_singleton.mpr (hh w hw)
      have hC := Finset.card_le_card hSub
      rw [hExact _ hd, Finset.card_singleton] at hC
      omega
    have hw' := Finset.mem_filter.mp hw
    have hwS := Finset.mem_of_mem_erase hw'.1
    have hN := (hS w hwS).trans (hS z hz).symm
    rcases (same_circle_equal_distance_iff hp₀ hN).mp hw'.2 with hE | hE
    · exact (hwz hE).elim
    · rwa [← hE]
  · intro hStable
    have hFixed := circle_reflect_fixed_card_one S p R hp hR (by omega) hS hStable
    have hFixEq : S.filter (fun z => reflect p z = z) = {p} := by
      have hs : {p} ⊆ S.filter (fun z => reflect p z = z) := by
        intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_filter.mpr ⟨hp, reflect_self hp₀⟩
      exact (Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_singleton, hFixed])).symm
    have hExact (d : ℝ) (hd : d ∈ U) : (distanceFiber T p d).card = 2 := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
      have hz' := Finset.mem_erase.mp hz
      have hSym : reflect p z ≠ z := by
        intro he
        have hh : z ∈ S.filter (fun z => reflect p z = z) := Finset.mem_filter.mpr ⟨hz'.2, he⟩
        rw [hFixEq, Finset.mem_singleton] at hh
        exact hz'.1 hh
      have hSymP : reflect p z ≠ p := by
        intro he
        have hh := congrArg (reflect p) he
        rw [reflect_involutive hp₀, reflect_self hp₀] at hh
        exact hz'.1 hh
      have hzR : reflect p z ∈ T := Finset.mem_erase.mpr ⟨hSymP, hStable z hz'.2⟩
      have hSub : {z, reflect p z} ⊆ distanceFiber T p (dist z p) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_filter.mpr ⟨hz, rfl⟩
        · have he := Finset.mem_singleton.mp hw
          subst w
          exact Finset.mem_filter.mpr ⟨hzR,
            (same_circle_equal_distance_iff hp₀ (reflect_normSq hp₀ z)).2 (Or.inr rfl)⟩
      have hLB := Finset.card_le_card hSub
      have hPair : ({z, reflect p z} : Finset ℂ).card = 2 := by simp [hSym.symm]
      rw [hPair] at hLB
      exact le_antisymm (hFib _) hLB
    have he : T.card = U.card * 2 := calc
      _ = ∑ d ∈ U, (distanceFiber T p d).card := hSum
      _ = ∑ _d ∈ U, (2 : ℕ) := Finset.sum_congr rfl hExact
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    change U.card = h
    omega

def minimalPins (S : Finset ℂ) (h : ℕ) : Finset ℂ :=
  S.filter (fun p => pinnedCount S p = h)

theorem odd_proper_divisor_le_third {m d : ℕ} (hm : m % 2 = 1) (hD : d ∣ m)
    (hLt : d < m) : 3 * d ≤ m := by
  obtain ⟨k, hk⟩ := hD
  have hk1 : 1 < k := by
    by_contra! hh
    have hcase : k = 0 ∨ k = 1 := by omega
    rcases hcase with rfl | rfl <;> simp_all
  have hk2 : k ≠ 2 := by
    intro he
    rw [he, Nat.mul_comm] at hk
    omega
  have hk3 : 3 ≤ k := by omega
  rw [hk, Nat.mul_comm 3 d]
  exact Nat.mul_le_mul_left d hk3

theorem odd_offcenter_of_small_minimal_set (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hS_card : S.card = 2 * h + 1) (hx : x ∉ S) (hx₀ : x ≠ 0)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2)
    (hSmall : (minimalPins S h).card ≤ h) :
    (S.card + 1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  have hOld (p : ℂ) (hp : p ∈ S) : h ≤ pinnedCount S p := by
    have hh := circle_old_pin_bound S 0 p R hR hp (fun z hz => by simpa using hS z hz)
    omega
  have hNew : h + 1 ≤ pinnedCount (insert x S) x := by
    have hh := circle_card_le_twice_distinct S 0 x R hx₀ (fun z hz => by simpa using hS z hz)
    rw [pinnedCount, Finset.erase_insert hx]
    omega
  have hEach (p : ℂ) (hp : p ∈ S) :
      h + 1 ≤ pinnedCount S p + (if p ∈ minimalPins S h then 1 else 0) := by
    have hh := hOld p hp
    split_ifs with he
    · omega
    · have hNe : pinnedCount S p ≠ h := fun hh => he (Finset.mem_filter.mpr ⟨hp, hh⟩)
      omega
  have hIndicators : (∑ p ∈ S, if p ∈ minimalPins S h then (1 : ℕ) else 0) =
      (minimalPins S h).card := by
    have hh : S.filter (· ∈ minimalPins S h) = minimalPins S h := by
      ext p
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp fun hp => (Finset.mem_filter.mp hp).1
    rw [← Finset.sum_filter, hh]; simp
  have hSum : S.card * (h + 1) ≤ (∑ p ∈ S, pinnedCount S p) + (minimalPins S h).card := calc
    _ = ∑ _p ∈ S, (h + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, (pinnedCount S p + if p ∈ minimalPins S h then 1 else 0) :=
      Finset.sum_le_sum (fun p hp => hEach p hp)
    _ = _ := by rw [Finset.sum_add_distrib, hIndicators]
  have hTransport : ∑ p ∈ S, pinnedCount S p ≤ ∑ p ∈ S, pinnedCount (insert x S) p :=
    Finset.sum_le_sum (fun p _ => pinnedCount_mono (Finset.subset_insert x S) p)
  have hChoose : (S.card + 1).choose 2 = S.card * (h + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, hS_card]
    rw [show (2 * h + 1 + 1) * (2 * h + 1) = ((2 * h + 1) * (h + 1)) * 2 by ring]
    omega
  rw [hChoose, Finset.sum_insert hx]
  have hAux (v d c t k new : ℕ) (h1 : v ≤ c + d) (h2 : c ≤ t)
      (h3 : d ≤ k) (h4 : k + 1 ≤ new) : v < new + t := by omega
  exact hAux _ _ _ _ h _ hSum hTransport hSmall hNew

theorem odd_offcenter_of_proper_minimal_divisor (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hS_card : S.card = 2 * h + 1) (hx : x ∉ S) (hx₀ : x ≠ 0)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2)
    (hDvd : (minimalPins S h).card ∣ S.card) (hPr : (minimalPins S h).card < S.card) :
    (S.card + 1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  have hTri : 3 * (minimalPins S h).card ≤ S.card :=
    odd_proper_divisor_le_third (by omega) hDvd hPr
  exact odd_offcenter_of_small_minimal_set S x R h hR hS_card hx hx₀ hS (by omega)


def exactMaps (S : Finset ℂ) (g : ℂ → ℂ) : Prop := S.image g = S

theorem exactMaps_comp {S : Finset ℂ} {g h : ℂ → ℂ}
    (hg : exactMaps S g) (hh : exactMaps S h) : exactMaps S (g ∘ h) := by
  change S.image g = S at hg
  change S.image h = S at hh
  change S.image (g ∘ h) = S
  rw [← Finset.image_image, hh, hg]

theorem exactMaps_stable {S : Finset ℂ} {g : ℂ → ℂ} (hg : exactMaps S g) :
    stable S g := by
  intro z hz
  rw [← (show S.image g = S from hg)]
  exact Finset.mem_image_of_mem _ hz

def rotation (S : Finset ℂ) (r : ℂ) : Prop := exactMaps S (fun z => r * z)

theorem rotation_one (S : Finset ℂ) : rotation S 1 := by simp [rotation, exactMaps]

theorem rotation_mul {S : Finset ℂ} {r s : ℂ} (hr : rotation S r) (hs : rotation S s) :
    rotation S (r * s) := by
  simpa only [rotation, Function.comp_def, mul_assoc] using
    (exactMaps_comp hr hs : exactMaps S ((fun z => r * z) ∘ (fun z => s * z)))

theorem rotation_ne_zero {S : Finset ℂ} {r a : ℂ} (ha : a ∈ S) (ha₀ : a ≠ 0)
    (hr : rotation S r) : r ≠ 0 := by
  intro hr₀
  have hag : a ∈ S.image (fun z => r * z) := by rwa [(show S.image _ = S from hr)]
  obtain ⟨z, _, h⟩ := Finset.mem_image.mp hag
  exact ha₀ (by simpa [hr₀] using h.symm)

theorem rotation_inv {S : Finset ℂ} {r : ℂ} (hr₀ : r ≠ 0) (hr : rotation S r) :
    rotation S r⁻¹ := by
  change S.image (fun z => r⁻¹ * z) = S
  calc
    _ = (S.image (fun z => r * z)).image (fun z => r⁻¹ * z) := by
      rw [(show S.image _ = S from hr)]
    _ = S := by simp [Finset.image_image, ← mul_assoc, hr₀]

def rotations (S : Finset ℂ) (a : ℂ) : Finset ℂ := by
  classical
  exact (S.image (fun z => z / a)).filter (rotation S)

theorem mem_rotations {S : Finset ℂ} {a r : ℂ} (ha : a ∈ S) (ha₀ : a ≠ 0) :
    r ∈ rotations S a ↔ rotation S r := by
  classical
  unfold rotations
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨r * a, exactMaps_stable hr a ha, mul_div_cancel_right₀ _ ha₀⟩, hr⟩

def rotOrbit (S : Finset ℂ) (a p : ℂ) : Finset ℂ :=
  (rotations S a).image (fun r => r * p)

theorem rotOrbit_card (S : Finset ℂ) (a p : ℂ) (hp : p ≠ 0) :
    (rotOrbit S a p).card = (rotations S a).card := by
  apply Finset.card_image_of_injOn
  exact fun _ _ _ _ h => mul_right_cancel₀ hp h

theorem mem_rotOrbit_self {S : Finset ℂ} {a : ℂ} (ha : a ∈ S) (ha₀ : a ≠ 0) (p : ℂ) :
    p ∈ rotOrbit S a p := by
  exact Finset.mem_image.mpr ⟨1, (mem_rotations ha ha₀).mpr (rotation_one S), one_mul p⟩

theorem rotOrbit_subset {S : Finset ℂ} {a p : ℂ}
    (ha : a ∈ S) (ha₀ : a ≠ 0) (hp : p ∈ S) : rotOrbit S a p ⊆ S := by
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  exact exactMaps_stable ((mem_rotations ha ha₀).mp hr) _ hp

theorem rotOrbit_eq_of_mem {S : Finset ℂ} {a p q : ℂ} (ha : a ∈ S) (ha₀ : a ≠ 0)
    (hq : q ∈ rotOrbit S a p) : rotOrbit S a q = rotOrbit S a p := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  have hrR := (mem_rotations ha ha₀).mp hr
  have hr₀ := rotation_ne_zero ha ha₀ hrR
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hsR := (mem_rotations ha ha₀).mp hs
    exact Finset.mem_image.mpr ⟨s * r, (mem_rotations ha ha₀).mpr (rotation_mul hsR hrR),
      mul_assoc _ _ _⟩
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hsR := (mem_rotations ha ha₀).mp hs
    have hSR := rotation_mul hsR (rotation_inv hr₀ hrR)
    refine Finset.mem_image.mpr ⟨s * r⁻¹, (mem_rotations ha ha₀).mpr hSR, ?_⟩
    rw [mul_assoc, ← mul_assoc r⁻¹, inv_mul_cancel₀ hr₀, one_mul]

theorem rotations_card_dvd (S : Finset ℂ) (a : ℂ) (ha : a ∈ S) (ha₀ : a ≠ 0)
    (hS : ∀ z ∈ S, z ≠ 0) : (rotations S a).card ∣ S.card := by
  let I := S.image (rotOrbit S a)
  have hF (O : Finset ℂ) (hO : O ∈ I) :
      (S.filter (fun z => rotOrbit S a z = O)).card = (rotations S a).card := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hO
    have he : S.filter (fun z => rotOrbit S a z = rotOrbit S a p) = rotOrbit S a p := by
      ext z
      constructor
      · intro hz
        rw [← (Finset.mem_filter.mp hz).2]
        exact mem_rotOrbit_self ha ha₀ z
      · intro hz
        exact Finset.mem_filter.mpr ⟨rotOrbit_subset ha ha₀ hp hz, rotOrbit_eq_of_mem ha ha₀ hz⟩
    rw [he, rotOrbit_card _ _ _ (hS p hp)]
  refine ⟨I.card, ?_⟩
  calc
    _ = ∑ O ∈ I, (S.filter (fun z => rotOrbit S a z = O)).card :=
      Finset.card_eq_sum_card_image _ _
    _ = ∑ _O ∈ I, (rotations S a).card := Finset.sum_congr rfl hF
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem rotations_card_lt_of_nontransitive {S : Finset ℂ} {a p q : ℂ}
    (ha : a ∈ S) (ha₀ : a ≠ 0) (hp : p ∈ S) (hp₀ : p ≠ 0) (hq : q ∈ S)
    (hn : ¬ ∃ r, rotation S r ∧ r * p = q) : (rotations S a).card < S.card := by
  rw [← rotOrbit_card S a p hp₀]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨rotOrbit_subset ha ha₀ hp, ?_⟩
  intro he
  have hq' : q ∈ rotOrbit S a p := by rwa [he]
  obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hq'
  exact hn ⟨r, (mem_rotations ha ha₀).mp hr, he⟩


def anti (r z : ℂ) : ℂ := r * star z
def antiRotation (S : Finset ℂ) (r : ℂ) : Prop := exactMaps S (anti r)

theorem dot_conj_formula (p z : ℂ) :
    ((2 * dot p z : ℝ) : ℂ) = star p * z + p * star z := by
  apply Complex.ext <;> simp [dot, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  <;> ring

theorem reflect_eq_anti {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    reflect p z = anti (p / star p) z := by
  have hs : star p ≠ 0 := by simpa using hp
  unfold reflect anti
  rw [Complex.ofReal_div, dot_conj_formula, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  change (star p * z + p * star z) / (star p * p) * p - z = p / star p * star z
  field_simp [hp, hs]
  ring

theorem anti_norm_one {S : Finset ℂ} {a r : ℂ} {R : ℝ}
    (ha : a ∈ S) (hR : 0 < R) (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2)
    (hr : antiRotation S r) : Complex.normSq r = 1 := by
  have h := hS (anti r a) (exactMaps_stable hr a ha)
  rw [anti, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hS a ha] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hR.ne') (by simpa only [one_mul] using h)

theorem mul_star_eq_one {r : ℂ} (hr : Complex.normSq r = 1) : r * star r = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hr, Complex.ofReal_one]

theorem anti_involutive {r : ℂ} (hr : Complex.normSq r = 1) (z : ℂ) :
    anti r (anti r z) = z := by
  simp only [anti, star_mul, star_star]
  rw [mul_left_comm r z, mul_star_eq_one hr, mul_one]

theorem anti_comp_anti {S : Finset ℂ} {r s : ℂ} (hr : antiRotation S r) (hs : antiRotation S s) :
    rotation S (r * star s) := by
  have he : anti r ∘ anti s = fun z => (r * star s) * z := by
    funext z
    simp [anti, Function.comp_def, star_mul, mul_assoc, mul_left_comm, mul_comm]
  have hh := exactMaps_comp hr hs
  rwa [he] at hh

theorem rot_comp_anti {S : Finset ℂ} {r s : ℂ} (hr : rotation S r) (hs : antiRotation S s) :
    antiRotation S (r * s) := by
  have he : ((fun z => r * z) ∘ anti s) = anti (r * s) := by
    funext z
    simp [Function.comp_def, anti, mul_assoc]
  have hh := exactMaps_comp hr hs
  rwa [he] at hh

def antiParameters (S : Finset ℂ) (a : ℂ) : Finset ℂ := by
  classical
  exact (S.image (fun z => z / star a)).filter (antiRotation S)

theorem mem_antiParameters {S : Finset ℂ} {a r : ℂ} (ha : a ∈ S) (ha₀ : a ≠ 0) :
    r ∈ antiParameters S a ↔ antiRotation S r := by
  classical
  unfold antiParameters
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hr
    have hs : star a ≠ 0 := by simpa using ha₀
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨anti r a, exactMaps_stable hr a ha, mul_div_cancel_right₀ _ hs⟩, hr⟩

theorem anti_parameter_of_fixed {r p : ℂ} (hp₀ : p ≠ 0) (hFix : anti r p = p) :
    r = p / star p := by
  have hps : star p ≠ 0 := by simpa using hp₀
  exact (eq_div_iff hps).2 hFix

theorem anti_fixed_minimal (S : Finset ℂ) (a r : ℂ) (R : ℝ) (h : ℕ)
    (ha : a ∈ S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) (hr : antiRotation S r) :
    ∃ p ∈ minimalPins S h, r = p / star p := by
  have hOne := anti_norm_one ha hR hS hr
  have he := fixed_card_same_parity S (anti r) (exactMaps_stable hr)
    (fun z _ => anti_involutive hOne z)
  have hpPos : 0 < (S.filter (fun p => anti r p = p)).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpPos
  have hp' := Finset.mem_filter.mp hp
  have hp₀ : p ≠ 0 := fun he₀ => (pow_pos hR 2).ne (by simpa [he₀] using hS p hp'.1)
  have hpar := anti_parameter_of_fixed hp₀ hp'.2
  have hStable : stable S (reflect p) := by
    intro z hz
    rw [reflect_eq_anti hp₀, ← hpar]
    exact exactMaps_stable hr z hz
  exact ⟨p, Finset.mem_filter.mpr
    ⟨hp'.1, (odd_minimal_pin_iff_reflect S p R h hp'.1 hR hm hS).mpr hStable⟩, hpar⟩

theorem minPin_parameter_anti {S : Finset ℂ} {R : ℝ} {h : ℕ} {p : ℂ}
    (hp : p ∈ minimalPins S h) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) : antiRotation S (p / star p) := by
  have hp' := Finset.mem_filter.mp hp
  have hp₀ : p ≠ 0 := fun he₀ => (pow_pos hR 2).ne (by simpa [he₀] using hS p hp'.1)
  have hStable := (odd_minimal_pin_iff_reflect S p R h hp'.1 hR hm hS).mp hp'.2
  have hExact : exactMaps S (reflect p) :=
    stable_image_eq hStable (fun z _ => reflect_involutive hp₀ z)
  have he : reflect p = anti (p / star p) := funext (reflect_eq_anti hp₀)
  rwa [he] at hExact

theorem minPin_parameter_inj (S : Finset ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    Set.InjOn (fun p : ℂ => p / star p) (minimalPins S h) := by
  intro p hp q hq he
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hp₀ : p ≠ 0 := fun he₀ => (pow_pos hR 2).ne (by simpa [he₀] using hS p hp'.1)
  have hq₀ : q ≠ 0 := fun he₀ => (pow_pos hR 2).ne (by simpa [he₀] using hS q hq'.1)
  have hStable := (odd_minimal_pin_iff_reflect S p R h hp'.1 hR hm hS).mp hp'.2
  have hc := circle_reflect_fixed_card_one S p R hp'.1 hR (by omega) hS hStable
  have hFixed : S.filter (fun z => reflect p z = z) = {p} := by
    have hs : {p} ⊆ S.filter (fun z => reflect p z = z) := by
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_filter.mpr ⟨hp'.1, reflect_self hp₀⟩
    exact (Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_singleton, hc])).symm
  change p / star p = q / star q at he
  have hFixQ : reflect p q = q := by
    rw [reflect_eq_anti hp₀, he, ← reflect_eq_anti hq₀, reflect_self hq₀]
  have hmem : q ∈ S.filter (fun z => reflect p z = z) := Finset.mem_filter.mpr ⟨hq'.1, hFixQ⟩
  rw [hFixed, Finset.mem_singleton] at hmem
  exact hmem.symm

theorem antiParameters_card_eq_minimal (S : Finset ℂ) (a : ℂ) (R : ℝ) (h : ℕ)
    (ha : a ∈ S) (ha₀ : a ≠ 0) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    (antiParameters S a).card = (minimalPins S h).card := by
  have he : antiParameters S a = (minimalPins S h).image (fun p => p / star p) := by
    ext r
    rw [mem_antiParameters ha ha₀]
    constructor
    · intro hr
      obtain ⟨p, hp, hpar⟩ := anti_fixed_minimal S a r R h ha hR hm hS hr
      exact Finset.mem_image.mpr ⟨p, hp, hpar.symm⟩
    · intro hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact minPin_parameter_anti hp hR hm hS
  rw [he, Finset.card_image_of_injOn (minPin_parameter_inj S R h hR hm hS)]

theorem antiParameters_card_eq_rotations (S : Finset ℂ) (a r₀ : ℂ) (R : ℝ)
    (ha : a ∈ S) (ha₀ : a ≠ 0) (hR : 0 < R)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) (h₀ : antiRotation S r₀) :
    (antiParameters S a).card = (rotations S a).card := by
  have hOne := anti_norm_one ha hR hS h₀
  have hr₀ : r₀ ≠ 0 := by
    intro he
    simp [he] at hOne
  have hCoset : antiParameters S a = (rotations S a).image (fun r => r * r₀) := by
    ext r
    rw [mem_antiParameters ha ha₀]
    constructor
    · intro hr
      have hRot := anti_comp_anti hr h₀
      refine Finset.mem_image.mpr ⟨r * star r₀, (mem_rotations ha ha₀).mpr hRot, ?_⟩
      rw [mul_assoc, mul_comm (star r₀) r₀, mul_star_eq_one hOne, mul_one]
    · intro hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      exact rot_comp_anti ((mem_rotations ha ha₀).mp hs) h₀
  rw [hCoset]
  exact Finset.card_image_of_injOn (fun _ _ _ _ he => mul_right_cancel₀ hr₀ he)

theorem odd_minimal_card_eq_rotations (S : Finset ℂ) (a : ℂ) (R : ℝ) (h : ℕ)
    (ha : a ∈ S) (ha₀ : a ≠ 0) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) (hB : (minimalPins S h).Nonempty) :
    (minimalPins S h).card = (rotations S a).card := by
  obtain ⟨p, hp⟩ := hB
  exact (antiParameters_card_eq_minimal S a R h ha ha₀ hR hm hS).symm.trans
    (antiParameters_card_eq_rotations S a _ R ha ha₀ hR hS (minPin_parameter_anti hp hR hm hS))

theorem odd_offcenter_of_nontransitive_rotations (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hS_card : S.card = 2 * h + 1) (hx : x ∉ S) (hx₀ : x ≠ 0)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2)
    (hNon : ∃ p ∈ S, ∃ q ∈ S, ¬ ∃ r, rotation S r ∧ r * p = q) :
    (S.card + 1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  obtain ⟨p, hp, q, hq, hn⟩ := hNon
  have hS₀ (p : ℂ) (hp : p ∈ S) : p ≠ 0 :=
    fun he => (pow_pos hR 2).ne (by simpa [he] using hS p hp)
  by_cases hB : (minimalPins S h).Nonempty
  · have he := odd_minimal_card_eq_rotations S p R h hp (hS₀ p hp) hR hS_card hS hB
    exact odd_offcenter_of_proper_minimal_divisor S x R h hR hS_card hx hx₀ hS
      (he ▸ rotations_card_dvd S p hp (hS₀ p hp) hS₀)
      (he ▸ rotations_card_lt_of_nontransitive hp (hS₀ p hp) hp (hS₀ p hp) hq hn)
  · refine odd_offcenter_of_small_minimal_set S x R h hR hS_card hx hx₀ hS ?_
    rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le h


theorem rotation_pow_card {S : Finset ℂ} {a r : ℂ}
    (ha : a ∈ S) (ha₀ : a ≠ 0) (hS : ∀ z ∈ S, z ≠ 0)
    (hr : rotation S r) : r ^ S.card = 1 := by
  have hr₀ := rotation_ne_zero ha ha₀ hr
  have hProd : (∏ z ∈ S, z) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS
  have hExact : S.image (fun z => r * z) = S := hr
  apply mul_right_cancel₀ hProd
  calc
    r ^ S.card * (∏ z ∈ S, z) = ∏ z ∈ S, r * z := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∏ z ∈ S.image (fun z => r * z), z := by
      rw [Finset.prod_image (fun z _ w _ he => mul_left_cancel₀ hr₀ he)]
    _ = 1 * (∏ z ∈ S, z) := by rw [hExact, one_mul]

def regularRootPolygon (S : Finset ℂ) : Prop :=
  ∃ a ∈ S, ∀ z : ℂ, z ∈ S ↔ z ^ S.card = a ^ S.card

def rotationallyTransitive (S : Finset ℂ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ r, rotation S r ∧ r * p = q

theorem regularRootPolygon_iff_transitive (S : Finset ℂ) (hNonempty : S.Nonempty)
    (hS : ∀ z ∈ S, z ≠ 0) : regularRootPolygon S ↔ rotationallyTransitive S := by
  constructor
  · rintro ⟨a, ha, hReg⟩ p hp q hq
    let r := q / p
    have hp₀ := hS p hp
    have hq₀ := hS q hq
    have hr₀ : r ≠ 0 := div_ne_zero hq₀ hp₀
    have hP : r ^ S.card = 1 := by
      dsimp [r]
      rw [div_pow, (hReg q).mp hq, (hReg p).mp hp, div_self (pow_ne_zero _ (hS a ha))]
    have hMaps : S.image (fun z => r * z) ⊆ S := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      apply (hReg _).mpr
      rw [mul_pow, hP, one_mul]
      exact (hReg _).mp hw
    have hCard : (S.image (fun z => r * z)).card = S.card :=
      Finset.card_image_of_injOn (fun u _ v _ he => mul_left_cancel₀ hr₀ he)
    exact ⟨r, Finset.eq_of_subset_of_card_le hMaps hCard.ge, div_mul_cancel₀ _ hp₀⟩
  · intro hT
    obtain ⟨a, ha⟩ := hNonempty
    have ha₀ := hS a ha
    have hP (z : ℂ) (hz : z ∈ S) : z ^ S.card = a ^ S.card := by
      obtain ⟨r, hr, rfl⟩ := hT a ha z hz
      rw [mul_pow, rotation_pow_card ha ha₀ hS hr, one_mul]
    refine ⟨a, ha, fun z => ⟨hP z, ?_⟩⟩
    intro hz
    by_contra hnot
    let P : Polynomial ℂ := Polynomial.X ^ S.card - Polynomial.C (a ^ S.card)
    have hNe : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Finset.card_pos.mpr ⟨a, ha⟩) _
    have hDeg : P.natDegree < (insert z S).card := by
      dsimp only [P]
      rw [Polynomial.natDegree_X_pow_sub_C, Finset.card_insert_of_not_mem hnot]
      omega
    have hRoots (w : ℂ) (hw : w ∈ insert z S) : P.eval w = 0 := by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp [P, hz]
      · simp [P, hP w hw]
    exact hNe (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ hRoots hDeg)

theorem odd_offcenter_of_nonregular_root_polygon (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hS_card : S.card = 2 * h + 1) (hx : x ∉ S) (hx₀ : x ≠ 0)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) (hn : ¬ regularRootPolygon S) :
    (S.card + 1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  have hNon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS₀ (z : ℂ) (hz : z ∈ S) : z ≠ 0 :=
    fun he => (pow_pos hR 2).ne (by simpa [he] using hS z hz)
  have he : ¬ rotationallyTransitive S := fun ht =>
    hn ((regularRootPolygon_iff_transitive S hNon hS₀).mpr ht)
  unfold rotationallyTransitive at he
  push_neg at he
  apply odd_offcenter_of_nontransitive_rotations S x R h hR hS_card hx hx₀ hS
  obtain ⟨p, hp, q, hq, he⟩ := he
  refine ⟨p, hp, q, hq, ?_⟩
  rintro ⟨r, hr, hEq⟩
  exact he r hr hEq


theorem odd_nonregular_minimal_count_le_third (S : Finset ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) (hn : ¬ regularRootPolygon S) :
    (minimalPins S h).card ≤ S.card / 3 := by
  have hNE : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS₀ (z : ℂ) (hz : z ∈ S) : z ≠ 0 :=
    fun he => (pow_pos hR 2).ne (by simpa [he] using hS z hz)
  have he : ¬ rotationallyTransitive S := fun ht =>
    hn ((regularRootPolygon_iff_transitive S hNE hS₀).mpr ht)
  unfold rotationallyTransitive at he
  push_neg at he
  obtain ⟨p, hp, q, hq, hnRot⟩ := he
  by_cases hB : (minimalPins S h).Nonempty
  · rw [odd_minimal_card_eq_rotations S p R h hp (hS₀ p hp) hR hm hS hB]
    have hb := rotations_card_dvd S p hp (hS₀ p hp) hS₀
    have hlt : (rotations S p).card < S.card := by
      refine rotations_card_lt_of_nontransitive hp (hS₀ p hp) hp (hS₀ p hp) hq ?_
      rintro ⟨r, hr, hr'⟩
      exact hnRot r hr hr'
    have hTri := odd_proper_divisor_le_third (by omega) hb hlt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le _


def pinLevels (S : Finset ℂ) (p : ℂ) : Finset ℝ :=
  (S.erase p).image (fun z => dist z p)

theorem pinLevels_card (S : Finset ℂ) (p : ℂ) : (pinLevels S p).card = pinnedCount S p := rfl

theorem regular_reflect_stable_of_image (S : Finset ℂ) (r p : ℂ)
    (hReg : regularRootPolygon S) (hr : r ≠ 0) (hp : p ∈ S)
    (hq : reflect r p ∈ S) : stable S (reflect r) := by
  obtain ⟨a, ha, hReg⟩ := hReg
  intro z hz
  apply (hReg _).mpr
  calc
    (reflect r z) ^ S.card = (r / star r) ^ S.card * star (z ^ S.card) := by
      rw [reflect_eq_anti hr, anti, mul_pow, star_pow]
    _ = (r / star r) ^ S.card * star (p ^ S.card) := by
      rw [(hReg z).mp hz, (hReg p).mp hp]
    _ = (reflect r p) ^ S.card := by
      rw [reflect_eq_anti hr, anti, mul_pow, star_pow]
    _ = a ^ S.card := (hReg _).mp hq

theorem regular_every_pin_minimal (S : Finset ℂ) (p : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hp : p ∈ S) (hR : 0 < R)
    (hm : S.card = 2 * h + 1) (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    pinnedCount S p = h := by
  have hp₀ : p ≠ 0 := fun he => (pow_pos hR 2).ne (by simpa [he] using hS p hp)
  apply (odd_minimal_pin_iff_reflect S p R h hp hR hm hS).mpr
  exact regular_reflect_stable_of_image S p p hReg hp₀ hp (by rwa [reflect_self hp₀])

theorem rotation_norm_one {S : Finset ℂ} {a r : ℂ} {R : ℝ}
    (ha : a ∈ S) (hR : 0 < R) (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2)
    (hr : rotation S r) : Complex.normSq r = 1 := by
  have h := hS (r * a) (exactMaps_stable hr a ha)
  rw [Complex.normSq_mul, hS a ha] at h
  exact mul_right_cancel₀ (pow_ne_zero _ hR.ne') (by simpa only [one_mul] using h)

theorem dist_mul_rotation {r : ℂ} (hr : Complex.normSq r = 1) (p q : ℂ) :
    dist (r * p) (r * q) = dist p q := by
  have hh : ‖r‖ = 1 := by simp [Complex.norm_def, hr]
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, Complex.norm_mul, hh, one_mul]

theorem pinLevels_rotation (S : Finset ℂ) (r p : ℂ) (h : rotation S r)
    (hr : Complex.normSq r = 1) : pinLevels S (r * p) = pinLevels S p := by
  have hr₀ : r ≠ 0 := fun he => by simp [he] at hr
  have hInj : Function.Injective (fun z : ℂ => r * z) := fun z w he => mul_left_cancel₀ hr₀ he
  have hErase := Finset.image_erase hInj S p
  rw [(show S.image (fun z => r * z) = S from h)] at hErase
  unfold pinLevels
  rw [← hErase, Finset.image_image]
  exact Finset.image_congr (fun z _ => dist_mul_rotation hr z p)

theorem pinLevels_eq_of_regular (S : Finset ℂ) (p q : ℂ) (R : ℝ)
    (hReg : regularRootPolygon S) (hp : p ∈ S) (hq : q ∈ S) (hR : 0 < R)
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) : pinLevels S q = pinLevels S p := by
  have hS₀ (z : ℂ) (hz : z ∈ S) : z ≠ 0 :=
    fun he => (pow_pos hR 2).ne (by simpa [he] using hS z hz)
  have hT := (regularRootPolygon_iff_transitive S ⟨p, hp⟩ hS₀).mp hReg
  obtain ⟨r, hr, rfl⟩ := hT p hp q hq
  exact pinLevels_rotation S r p hr (rotation_norm_one hp hR hS hr)

theorem pinLevels_insert (S : Finset ℂ) (x p : ℂ) (hx : x ≠ p) :
    pinLevels (insert x S) p = insert (dist x p) (pinLevels S p) := by
  rw [pinLevels, Finset.erase_insert_of_ne hx, Finset.image_insert]
  rfl

theorem regular_offaxis_dist_inj (S : Finset ℂ) (x : ℂ) (R : ℝ)
    (hReg : regularRootPolygon S) (hx₀ : x ≠ 0) (hNo : ¬ stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    Set.InjOn (fun z => dist z x) S := by
  intro p hp q hq he
  rcases (same_circle_equal_distance_iff hx₀ ((hS p hp).trans (hS q hq).symm)).mp he with hh | hh
  · exact hh
  · exact (hNo (regular_reflect_stable_of_image S x q hReg hx₀ hq (hh ▸ hp))).elim

theorem regular_offaxis_exists_new (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx₀ : x ≠ 0) (hNo : ¬ stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    ∃ p ∈ S, dist x p ∉ pinLevels S p := by
  by_contra! hn
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hInj := regular_offaxis_dist_inj S x R hReg hx₀ hNo hS
  have hSub : S.image (fun z => dist z x) ⊆ pinLevels S a := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    rw [← pinLevels_eq_of_regular S a p R hReg ha hp hR hS, dist_comm]
    exact hn p hp
  have hh := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hInj, pinLevels_card,
    regular_every_pin_minimal S a R h hReg ha hR hm hS] at hh
  omega

theorem odd_offcenter_regular_offaxis_strict (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx : x ∉ S) (hx₀ : x ≠ 0) (hNo : ¬ stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    (S.card + 1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  obtain ⟨p, hp, hNew⟩ := regular_offaxis_exists_new S x R h hReg hR hm hx₀ hNo hS
  have hxP : x ≠ p := fun he => hx (he ▸ hp)
  have hP : pinnedCount (insert x S) p = h + 1 := by
    rw [← pinLevels_card, pinLevels_insert S x p hxP, Finset.card_insert_of_not_mem hNew,
      pinLevels_card, regular_every_pin_minimal S p R h hReg hp hR hm hS]
  have hX : pinnedCount (insert x S) x = S.card := by
    rw [pinnedCount, Finset.erase_insert hx, Finset.card_image_of_injOn
      (regular_offaxis_dist_inj S x R hReg hx₀ hNo hS)]
  have hOther (q : ℂ) (hq : q ∈ S.erase p) : h ≤ pinnedCount (insert x S) q := by
    have hh := pinnedCount_mono (Finset.subset_insert x S) q
    rwa [regular_every_pin_minimal S q R h hReg (Finset.mem_of_mem_erase hq) hR hm hS] at hh
  have hSum := Finset.sum_le_sum hOther
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp] at hSum
  have hSplit := Finset.sum_erase_add S (fun q => pinnedCount (insert x S) q) hp
  have hChoose : (S.card + 1).choose 2 = S.card * (h + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, hm]
    rw [show (2 * h + 1 + 1) * (2 * h + 1) = ((2 * h + 1) * (h + 1)) * 2 by ring]
    omega
  change (∑ q ∈ S.erase p, pinnedCount (insert x S) q) + pinnedCount (insert x S) p =
    ∑ q ∈ S, pinnedCount (insert x S) q at hSplit
  rw [hChoose, Finset.sum_insert hx, hX, ← hSplit, hP]
  have hBase : (S.card - 1) * h + h = S.card * h := calc
    _ = (S.card - 1 + 1) * h := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
  rw [Nat.mul_succ, ← hBase]
  have hAux (a b c d : ℕ) (he : a ≤ d) : a + b + c < c + (d + (b + 1)) := by omega
  exact hAux _ _ _ _ hSum


theorem card_image_le_of_same_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ S, ∀ b ∈ S, g a = g b → f a = f b) :
    (S.image f).card ≤ (S.image g).card := by
  classical
  have hPre (y : S.image f) : ∃ z ∈ S, f z = (y : β) := Finset.mem_image.mp y.prop
  let w := fun y => Classical.choose (hPre y)
  have hw (y : S.image f) : w y ∈ S ∧ f (w y) = (y : β) :=
    Classical.choose_spec (hPre y)
  let F : ↑(S.image f) → ↑(S.image g) := fun y => ⟨g (w y), Finset.mem_image_of_mem _ (hw y).1⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro a b he
  apply Subtype.ext
  exact (hw a).2.symm.trans ((h (w a) (hw a).1 (w b) (hw b).1 (congrArg Subtype.val he)).trans (hw b).2)

theorem card_image_eq_of_same_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) :
    (S.image f).card = (S.image g).card :=
  le_antisymm (card_image_le_of_same_fibers S f g fun a ha b hb => (h a ha b hb).mpr)
    (card_image_le_of_same_fibers S g f fun a ha b hb => (h a ha b hb).mp)

theorem image_dist_card_self_pin (S : Finset ℂ) (p : ℂ) (hp : p ∈ S) :
    (S.image (fun z => dist z p)).card = pinnedCount S p + 1 := by
  have hZero : 0 ∉ pinLevels S p := by
    intro h0
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h0
    exact (Finset.mem_erase.mp hz).1 (dist_eq_zero.mp he)
  have hImage : S.image (fun z => dist z p) = insert 0 (pinLevels S p) := by
    conv_lhs => rw [← Finset.insert_erase hp]
    rw [Finset.image_insert, dist_self]
    rfl
  rw [hImage, Finset.card_insert_of_not_mem hZero, pinLevels_card]

theorem regular_axial_new_pin_count (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx : x ∉ S) (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    pinnedCount (insert x S) x = h + 1 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hExact : exactMaps S (reflect x) := stable_image_eq hAx (fun z _ => reflect_involutive hx₀ z)
  have he : reflect x = anti (x / star x) := funext (reflect_eq_anti hx₀)
  rw [he] at hExact
  obtain ⟨p, hp, hParam⟩ := anti_fixed_minimal S a (x / star x) R h ha hR hm hS hExact
  have hp' := Finset.mem_filter.mp hp
  have hp₀ : p ≠ 0 := fun he => (pow_pos hR 2).ne (by simpa [he] using hS p hp'.1)
  have hFlip : reflect x = reflect p := by
    rw [he, hParam]
    exact (funext (reflect_eq_anti hp₀)).symm
  have hLevels : (S.image (fun z => dist z x)).card = (S.image (fun z => dist z p)).card := by
    apply card_image_eq_of_same_fibers
    intro z hz w hw
    have hn := (hS z hz).trans (hS w hw).symm
    rw [same_circle_equal_distance_iff hx₀ hn, same_circle_equal_distance_iff hp₀ hn, hFlip]
  rw [pinnedCount, Finset.erase_insert hx, hLevels, image_dist_card_self_pin S p hp'.1, hp'.2]

def newPins (S : Finset ℂ) (x : ℂ) : Finset ℂ :=
  S.filter (fun p => dist x p ∉ pinLevels S p)

theorem regular_insert_sum (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx : x ∉ S) (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    (∑ p ∈ S, pinnedCount (insert x S) p) = S.card * h + (newPins S x).card := by
  have hEach (p : ℂ) (hp : p ∈ S) :
      pinnedCount (insert x S) p = h + (if p ∈ newPins S x then 1 else 0) := by
    have hxP : x ≠ p := fun he => hx (he ▸ hp)
    rw [← pinLevels_card, pinLevels_insert S x p hxP, Finset.card_insert_eq_ite,
      pinLevels_card, regular_every_pin_minimal S p R h hReg hp hR hm hS]
    by_cases he : dist x p ∈ pinLevels S p
    · have hpN : p ∉ newPins S x := fun hmem => (Finset.mem_filter.mp hmem).2 he
      simp [he, hpN]
    · have hpN : p ∈ newPins S x := Finset.mem_filter.mpr ⟨hp, he⟩
      simp [he, hpN]
  have hIndicators : (∑ p ∈ S, if p ∈ newPins S x then (1 : ℕ) else 0) = (newPins S x).card := by
    have hf : S.filter (· ∈ newPins S x) = newPins S x := by
      ext p; simp only [Finset.mem_filter]
      exact and_iff_right_of_imp fun hp => (Finset.mem_filter.mp hp).1
    rw [← Finset.sum_filter, hf]; simp
  calc
    _ = ∑ p ∈ S, (h + (if p ∈ newPins S x then 1 else 0)) := Finset.sum_congr rfl hEach
    _ = _ := by simp only [Finset.sum_add_distrib, hIndicators, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem regular_axial_fishburn_iff_new (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx : x ∉ S) (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    ((S.card + 1).choose 2 ≤ ∑ p ∈ insert x S, pinnedCount (insert x S) p) ↔
      h ≤ (newPins S x).card := by
  have hChoose : (S.card + 1).choose 2 = S.card * (h + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, hm]
    rw [show (2 * h + 1 + 1) * (2 * h + 1) = ((2 * h + 1) * (h + 1)) * 2 by ring]
    omega
  rw [Finset.sum_insert hx, regular_axial_new_pin_count S x R h hR hm hx hx₀ hAx hS,
    regular_insert_sum S x R h hReg hR hm hx hS, hChoose, Nat.mul_succ]
  omega

theorem regular_axial_fishburn_strict_iff_new (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx : x ∉ S) (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    ((S.card + 1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p) ↔
      h < (newPins S x).card := by
  have hChoose : (S.card + 1).choose 2 = S.card * (h + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, hm]
    rw [show (2 * h + 1 + 1) * (2 * h + 1) = ((2 * h + 1) * (h + 1)) * 2 by ring]
    omega
  rw [Finset.sum_insert hx, regular_axial_new_pin_count S x R h hR hm hx hx₀ hAx hS,
    regular_insert_sum S x R h hReg hR hm hx hS, hChoose, Nat.mul_succ]
  omega

theorem regular_axial_has_new_pin (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx : x ∉ S) (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) : (newPins S x).Nonempty := by
  by_contra hEmpty
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hSub : S.image (fun z => dist z x) ⊆ pinLevels S a := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    rw [← pinLevels_eq_of_regular S a p R hReg ha hp hR hS, dist_comm]
    by_contra hn
    exact hEmpty ⟨p, Finset.mem_filter.mpr ⟨hp, hn⟩⟩
  have hh := Finset.card_le_card hSub
  have hX := regular_axial_new_pin_count S x R h hR hm hx hx₀ hAx hS
  rw [pinnedCount, Finset.erase_insert hx] at hX
  rw [hX, pinLevels_card, regular_every_pin_minimal S a R h hReg ha hR hm hS] at hh
  omega

theorem regular_axial_three (S : Finset ℂ) (x : ℂ) (R : ℝ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 3)
    (hx : x ∉ S) (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    (S.card + 1).choose 2 ≤ ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  have hc : S.card = 2 * 1 + 1 := hm
  exact (regular_axial_fishburn_iff_new S x R 1 hReg hR hc hx hx₀ hAx hS).mpr
    (Finset.card_pos.mpr (regular_axial_has_new_pin S x R 1 hReg hR hc hx hx₀ hAx hS))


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
#print axioms FishburnCircular.card_even_of_fixed_free
#print axioms FishburnCircular.fixed_card_same_parity
#print axioms FishburnCircular.reflect_self
#print axioms FishburnCircular.reflect_fixed_eq_or_neg
#print axioms FishburnCircular.circle_reflect_fixed_card_one
#print axioms FishburnCircular.odd_minimal_pin_iff_reflect
#print axioms FishburnCircular.odd_proper_divisor_le_third
#print axioms FishburnCircular.odd_offcenter_of_small_minimal_set
#print axioms FishburnCircular.odd_offcenter_of_proper_minimal_divisor
#print axioms FishburnCircular.rotation_mul
#print axioms FishburnCircular.rotation_inv
#print axioms FishburnCircular.mem_rotations
#print axioms FishburnCircular.rotOrbit_card
#print axioms FishburnCircular.rotOrbit_eq_of_mem
#print axioms FishburnCircular.rotations_card_dvd
#print axioms FishburnCircular.rotations_card_lt_of_nontransitive
#print axioms FishburnCircular.dot_conj_formula
#print axioms FishburnCircular.reflect_eq_anti
#print axioms FishburnCircular.anti_norm_one
#print axioms FishburnCircular.anti_involutive
#print axioms FishburnCircular.anti_comp_anti
#print axioms FishburnCircular.rot_comp_anti
#print axioms FishburnCircular.anti_fixed_minimal
#print axioms FishburnCircular.minPin_parameter_inj
#print axioms FishburnCircular.antiParameters_card_eq_minimal
#print axioms FishburnCircular.antiParameters_card_eq_rotations
#print axioms FishburnCircular.odd_minimal_card_eq_rotations
#print axioms FishburnCircular.odd_offcenter_of_nontransitive_rotations
#print axioms FishburnCircular.rotation_pow_card
#print axioms FishburnCircular.regularRootPolygon_iff_transitive
#print axioms FishburnCircular.odd_offcenter_of_nonregular_root_polygon
#print axioms FishburnCircular.odd_nonregular_minimal_count_le_third
#print axioms FishburnCircular.regular_reflect_stable_of_image
#print axioms FishburnCircular.regular_every_pin_minimal
#print axioms FishburnCircular.pinLevels_rotation
#print axioms FishburnCircular.pinLevels_eq_of_regular
#print axioms FishburnCircular.regular_offaxis_dist_inj
#print axioms FishburnCircular.regular_offaxis_exists_new
#print axioms FishburnCircular.odd_offcenter_regular_offaxis_strict
#print axioms FishburnCircular.card_image_eq_of_same_fibers
#print axioms FishburnCircular.regular_axial_new_pin_count
#print axioms FishburnCircular.regular_insert_sum
#print axioms FishburnCircular.regular_axial_fishburn_iff_new
#print axioms FishburnCircular.regular_axial_fishburn_strict_iff_new
#print axioms FishburnCircular.regular_axial_has_new_pin
#print axioms FishburnCircular.regular_axial_three
