import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FishburnAxialScalar

noncomputable section

def levelSq (β r : ℝ) : ℝ := 1 + r ^ 2 - 2 * r * Real.cos β
def chordSq (β : ℝ) : ℝ := 2 - 2 * Real.cos β
def chord (β : ℝ) : ℝ := 2 * Real.sin (β / 2)
def circleRay (β : ℝ) : ℂ := ⟨Real.cos β, Real.sin β⟩
def level (β r : ℝ) : ℝ := ‖circleRay β - (r : ℂ)‖

theorem sin_theta_le_sin_beta {θ β : ℝ} (hθ : 0 ≤ θ) (h₁ : θ ≤ β)
    (h₂ : β + θ ≤ Real.pi) : Real.sin θ ≤ Real.sin β := by
  have hpi := Real.pi_pos
  by_cases h : β ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h₁
  · rw [← Real.sin_pi_sub β]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem levelSq_mono {β r s : ℝ} (hr : Real.cos β ≤ r) (hrs : r ≤ s) :
    levelSq β r ≤ levelSq β s := by
  have h := mul_nonneg (sub_nonneg.mpr hrs) (show 0 ≤ s + r - 2 * Real.cos β by linarith)
  unfold levelSq
  nlinarith

theorem levelSq_at_cos_minus_lower (θ β : ℝ) :
    levelSq β (Real.cos θ) - chordSq (β - θ) =
      Real.sin θ * (2 * Real.sin β - Real.sin θ) := by
  unfold levelSq chordSq
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem interior_radial_gap {θ β r : ℝ} (hθ : 0 < θ) (hβ : θ ≤ β)
    (hTop : β + θ ≤ Real.pi) (hr : Real.cos θ ≤ r) (hr₁ : r ≤ 1) :
    chordSq (β - θ) < levelSq β r ∧ levelSq β r < chordSq (β + θ) := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith : β ≤ Real.pi) hβ
  have hs := sin_theta_le_sin_beta hθ.le hβ hTop
  have hp := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hl := levelSq_mono hcos hr
  have hu := levelSq_mono (hcos.trans hr) hr₁
  constructor
  · have he := levelSq_at_cos_minus_lower θ β
    have hz := mul_pos hp (show 0 < 2 * Real.sin β - Real.sin θ by linarith)
    linarith
  · have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (hθ.le.trans hβ) hTop
      (show β < β + θ by linarith)
    unfold levelSq at hu
    unfold levelSq chordSq
    linarith

theorem level_sq (β r : ℝ) : level β r ^ 2 = levelSq β r := by
  unfold level levelSq
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circleRay, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq β]

theorem chord_sq (β : ℝ) : chord β ^ 2 = chordSq β := by
  have h := Real.cos_two_mul (β / 2)
  rw [show 2 * (β / 2) = β by ring] at h
  unfold chord chordSq
  nlinarith [Real.sin_sq_add_cos_sq (β / 2)]

theorem chord_nonneg {β : ℝ} (hβ : 0 ≤ β) (hπ : β ≤ 2 * Real.pi) : 0 ≤ chord β := by
  unfold chord
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := β / 2) (by linarith) (by linarith)
  positivity

theorem level_one_chord {β : ℝ} (hβ : 0 ≤ β) (hπ : β ≤ 2 * Real.pi) :
    level β 1 = chord β := by
  have he : level β 1 ^ 2 = chord β ^ 2 := by
    rw [level_sq, chord_sq]
    unfold levelSq chordSq
    ring
  have hp : 0 ≤ level β 1 := norm_nonneg _
  have hq := chord_nonneg hβ hπ
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
  · exact h
  · linarith

theorem radial_displacement {β r : ℝ} (hr : 1 ≤ r) :
    |level β r - level β 1| ≤ r - 1 := by
  unfold level
  have hh := abs_norm_sub_norm_le (circleRay β - (r : ℂ)) (circleRay β - ((1 : ℝ) : ℂ))
  have he : circleRay β - (r : ℂ) - (circleRay β - ((1 : ℝ) : ℂ)) =
      ((1 - r : ℝ) : ℂ) := by push_cast; ring
  rw [he] at hh
  change _ ≤ ‖((1 - r : ℝ) : ℂ)‖ at hh
  have hNorm : ‖((1 - r : ℝ) : ℂ)‖ = r - 1 :=
    (Complex.norm_real (1 - r)).trans (by rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub])
  exact hh.trans_eq hNorm

theorem cos_fourth_gt_seven_tenths : (7 / 10 : ℝ) < Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  by_contra! h
  have hh := mul_nonneg (show 0 ≤ (7 / 5 : ℝ) - Real.sqrt 2 by linarith)
    (show 0 ≤ (7 / 5 : ℝ) + Real.sqrt 2 by positivity)
  nlinarith

theorem cos_gap_lower {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 2 / 7) :
    (11 / 20 : ℝ) ≤ Real.cos (Real.pi / 4 + θ / 2) := by
  have hs₀ : 0 ≤ θ / 2 := by linarith
  have hh := mul_nonneg (show 0 ≤ 1 / 7 - θ / 2 by linarith) (show 0 ≤ 1 / 7 + θ / 2 by linarith)
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
  have hc' : (97 / 98 : ℝ) ≤ Real.cos (θ / 2) := by nlinarith
  have hSin := Real.sin_le hs₀
  have hSin₀ := Real.sin_nonneg_of_nonneg_of_le_pi hs₀
    (by linarith [Real.pi_gt_three] : θ / 2 ≤ Real.pi)
  have ha := mul_le_mul cos_fourth_gt_seven_tenths.le hc' (by norm_num)
    (by linarith [cos_fourth_gt_seven_tenths])
  have hb := mul_le_mul_of_nonneg_right (Real.sin_le_one (Real.pi / 4)) hSin₀
  rw [Real.cos_add]
  nlinarith

theorem chord_hasDerivAt (u : ℝ) : HasDerivAt chord (Real.cos (u / 2)) u := by
  have h : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (u / 2) * (1 / 2)) u :=
    by simpa only [Function.comp_def, id_eq] using
      (Real.hasDerivAt_sin (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  convert h.const_mul 2 using 1
  ring

theorem chord_gap_of_range {u v θ : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ Real.pi / 2 + θ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 2 / 7) :
    (11 / 20 : ℝ) * (v - u) ≤ chord v - chord u := by
  have hC : Continuous chord := by unfold chord; fun_prop
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope chord (fun x => Real.cos (x / 2))
    huv hC.continuousOn (fun x _ => chord_hasDerivAt x)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ c / 2 by linarith [hc.1])
    (show Real.pi / 4 + θ / 2 ≤ Real.pi by linarith [Real.pi_gt_three])
    (show c / 2 ≤ Real.pi / 4 + θ / 2 by linarith [hc.2])
  have hh := (cos_gap_lower hθ hθ').trans (hcos.trans_eq he)
  exact (le_div_iff₀ (sub_pos.mpr huv)).mp hh

theorem radial_upper_gap {θ r : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 2 / 7)
    (hr : r < Real.cos θ / Real.cos (2 * θ)) :
    r - 1 < (21 / 41 : ℝ) * θ := by
  have hh := mul_nonneg (show 0 ≤ (2 / 7 : ℝ) - θ by linarith) (show 0 ≤ 2 / 7 + θ by linarith)
  have hcos : 1 - 2 * θ ^ 2 ≤ Real.cos (2 * θ) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2 * θ)]
  have hc₀ : 0 < Real.cos (2 * θ) := by nlinarith
  have hDiff : Real.cos θ - Real.cos (2 * θ) ≤ (3 / 2 : ℝ) * θ ^ 2 := by
    rw [Real.cos_sub_cos, show (θ + 2 * θ) / 2 = 3 * θ / 2 by ring,
      show (θ - 2 * θ) / 2 = -(θ / 2) by ring, Real.sin_neg]
    have ha : 0 ≤ Real.sin (3 * θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hb : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hn₁ := Real.sin_le (show 0 ≤ 3 * θ / 2 by linarith)
    have hn₂ := Real.sin_le (show 0 ≤ θ / 2 by linarith)
    have hm := mul_le_mul hn₁ hn₂ hb (by linarith)
    nlinarith
  have ht := mul_nonneg hθ.le (mul_nonneg (sub_nonneg.mpr hθ')
    (show 0 ≤ (42 / 41 : ℝ) * θ + 147 / 82 by linarith))
  have hR : (3 / 2 : ℝ) * θ ^ 2 ≤ (21 / 41 : ℝ) * θ * (1 - 2 * θ ^ 2) := by
    nlinarith only [ht]
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hcos (show 0 ≤ (21 / 41 : ℝ) * θ by positivity))
  have hn := (lt_div_iff₀ hc₀).mp hr
  exact lt_of_mul_lt_mul_right (by linarith [hDiff.trans hR']) hc₀.le

theorem outer_radial_gap {θ β r : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 2 / 7)
    (h₁ : θ ≤ β) (h₂ : β ≤ Real.pi / 2) (hr₁ : 1 ≤ r)
    (hr : r < Real.cos θ / Real.cos (2 * θ)) :
    chord (β - θ) < level β r ∧ level β r < chord (β + θ) := by
  have hLow := chord_gap_of_range (u := β - θ) (v := β) (θ := θ)
    (by linarith) (by linarith) (by linarith) hθ.le hθ'
  have hUp := chord_gap_of_range (u := β) (v := β + θ) (θ := θ)
    (by linarith) (by linarith) (by linarith) hθ.le hθ'
  have hDisp := radial_displacement (β := β) hr₁
  rw [level_one_chord (by linarith : 0 ≤ β) (by linarith [Real.pi_pos])] at hDisp
  obtain ⟨hL, hR⟩ := abs_le.mp hDisp
  have hSmall := radial_upper_gap hθ hθ' hr
  constructor <;> linarith

theorem pentagon_one_level_new (r : ℝ) (hr : 1 ≤ r) :
    let θ := Real.pi / 5
    (0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ)) ∨ chordSq (4 * θ) < levelSq (3 * θ) r := by
  let θ := Real.pi / 5
  change (0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ)) ∨ chordSq (4 * θ) < levelSq (3 * θ) r
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < 63 / 100 := by dsimp [θ]; linarith [Real.pi_lt_d2]
  have hc : 4 / 5 < Real.cos θ := by
    have hSq := mul_pos (show 0 < 63 / 100 - θ by linarith) (show 0 < 63 / 100 + θ by linarith)
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hone : 1 < chordSq (2 * θ) := by
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 3) (y := 2 * θ)
      (by positivity) (by dsimp [θ]; linarith [Real.pi_pos]) (by dsimp [θ]; linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hcos
    unfold chordSq
    linarith
  by_cases hr' : r ≤ 3 / 2
  · left
    have hUpper := levelSq_mono ((Real.cos_le_one θ).trans hr) hr'
    unfold levelSq at hUpper ⊢
    constructor
    · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by dsimp [θ]; linarith [Real.pi_pos])
      nlinarith [sq_nonneg (r - Real.cos θ), sq_pos_of_pos hs, Real.sin_sq_add_cos_sq θ]
    · linarith
  · right
    have hLower := levelSq_mono (show Real.cos (3 * θ) ≤ 3 / 2 by linarith [Real.cos_le_one (3 * θ)])
      (le_of_not_ge hr')
    have hh : Real.cos (3 * θ) = -Real.sin (Real.pi / 10) := by
      dsimp [θ]
      rw [show 3 * (Real.pi / 5) = Real.pi / 10 + Real.pi / 2 by ring, Real.cos_add]
      simp
    have hsin : 3 / 10 < Real.sin (Real.pi / 10) := by
      have hlo : 314 / 1000 < Real.pi / 10 := by linarith [Real.pi_gt_d2]
      have hhi : Real.pi / 10 < 315 / 1000 := by linarith [Real.pi_lt_d2]
      have hCub := pow_le_pow_left₀ (show 0 ≤ Real.pi / 10 by positivity) hhi.le 3
      have hSin := Real.sin_gt_sub_cube (x := Real.pi / 10) (by positivity) (by linarith)
      linarith
    have hLevel : 4 < levelSq (3 * θ) (3 / 2) := by
      unfold levelSq
      rw [hh]
      linarith
    have hOld : chordSq (4 * θ) ≤ 4 := by
      unfold chordSq
      linarith [Real.neg_one_le_cos (4 * θ)]
    exact (hOld.trans_lt hLevel).trans_le hLower


theorem radial_lower_gap {θ β r : ℝ} (hθ : 0 < θ) (hβ : θ ≤ β)
    (hTop : β + θ ≤ Real.pi) (hr : Real.cos θ ≤ r) :
    chordSq (β - θ) < levelSq β r := by
  have hh := (interior_radial_gap hθ hβ hTop (le_rfl : Real.cos θ ≤ Real.cos θ)
    (Real.cos_le_one θ)).1
  exact hh.trans_le (levelSq_mono
    (Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith) hβ) hr)

theorem chordSq_two_theta (θ : ℝ) : chordSq (2 * θ) = 4 * Real.sin θ ^ 2 := by
  unfold chordSq
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem first_level_outer_gap {θ r : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi)
    (hc : (1 / 2 : ℝ) < Real.cos (2 * θ)) (hr₁ : 1 ≤ r)
    (hr : r ≤ Real.cos θ / Real.cos (2 * θ)) :
    0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have hl : 0 < levelSq θ r := by
    unfold levelSq
    nlinarith [sq_nonneg (r - Real.cos θ), sq_pos_of_pos hs, Real.sin_sq_add_cos_sq θ]
  have hCos : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc₀ : 0 < Real.cos (2 * θ) := by linarith
  have hAt : levelSq θ (Real.cos θ / Real.cos (2 * θ)) * Real.cos (2 * θ) ^ 2 =
      Real.sin θ ^ 2 := by
    let u := Real.cos θ / Real.cos (2 * θ)
    let t := Real.cos (2 * θ)
    change levelSq θ u * t ^ 2 = _
    have hU : u * t = Real.cos θ := div_mul_cancel₀ _ hc₀.ne'
    calc
      _ = t ^ 2 + (u * t) ^ 2 - 2 * (u * t) * Real.cos θ * t := by unfold levelSq; ring
      _ = t ^ 2 + Real.cos θ ^ 2 - 2 * Real.cos θ * Real.cos θ * t := by rw [hU]
      _ = 1 - Real.cos θ ^ 2 := by dsimp [t]; rw [hCos]; ring
      _ = _ := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have ht : (1 : ℝ) < 4 * Real.cos (2 * θ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < Real.cos (2 * θ) + 1 / 2 by linarith)]
  have hh := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hs)
  have hUpper : levelSq θ (Real.cos θ / Real.cos (2 * θ)) < chordSq (2 * θ) := by
    apply lt_of_mul_lt_mul_right (a := Real.cos (2 * θ) ^ 2) _ (by positivity)
    rw [hAt, chordSq_two_theta]
    nlinarith only [hh]
  exact ⟨hl, (levelSq_mono ((Real.cos_le_one θ).trans hr₁) hr).trans_lt hUpper⟩

theorem heptagon_two_levels_new (r : ℝ) (hr₁ : 1 ≤ r)
    (hr : r < Real.cos (Real.pi / 7) / Real.cos (2 * (Real.pi / 7))) :
    let θ := Real.pi / 7
    (0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ)) ∧
    (chordSq (2 * θ) < levelSq (3 * θ) r ∧ levelSq (3 * θ) r < chordSq (4 * θ)) := by
  let θ := Real.pi / 7
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hπ := Real.pi_pos
  have hc : (1 / 2 : ℝ) < Real.cos (2 * θ) := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    dsimp [θ]
    linarith
  have hc₀ : 0 < Real.cos (2 * θ) := by linarith
  have hcos3 : Real.cos (3 * θ) = -Real.cos (4 * θ) := by
    rw [← Real.cos_pi_sub, show Real.pi - 4 * θ = 3 * θ by dsimp [θ]; ring]
  have hcos6 : Real.cos (6 * θ) = -Real.cos θ := by
    rw [← Real.cos_pi_sub, show Real.pi - θ = 6 * θ by dsimp [θ]; ring]
  have hProd : Real.cos (2 * θ) * (1 - 2 * Real.cos (4 * θ)) = Real.cos θ := by
    have hAdd := Real.cos_add (2 * θ) (4 * θ)
    have hSub := Real.cos_sub (2 * θ) (4 * θ)
    rw [show 2 * θ + 4 * θ = 6 * θ by ring, hcos6] at hAdd
    rw [show 2 * θ - 4 * θ = -(2 * θ) by ring, Real.cos_neg] at hSub
    nlinarith only [hAdd, hSub]
  have hu : Real.cos θ / Real.cos (2 * θ) = 1 - 2 * Real.cos (4 * θ) := by
    exact (div_eq_iff hc₀.ne').2 (by linarith [hProd, mul_comm (Real.cos (2 * θ)) (1 - 2 * Real.cos (4 * θ))])
  have hAt : levelSq (3 * θ) (Real.cos θ / Real.cos (2 * θ)) = chordSq (4 * θ) := by
    rw [hu]
    unfold levelSq chordSq
    rw [hcos3]
    ring
  have hUpper : levelSq (3 * θ) r < levelSq (3 * θ) (Real.cos θ / Real.cos (2 * θ)) := by
    have hPos := mul_pos (sub_pos.mpr hr)
      (show 0 < Real.cos θ / Real.cos (2 * θ) + r - 2 * Real.cos (3 * θ) by
        linarith [Real.cos_le_one (3 * θ)])
    unfold levelSq
    nlinarith
  change (0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ)) ∧
    (chordSq (2 * θ) < levelSq (3 * θ) r ∧ levelSq (3 * θ) r < chordSq (4 * θ))
  exact ⟨first_level_outer_gap hθ (by dsimp [θ]; linarith) hc hr₁ hr.le,
    (show chordSq (2 * θ) < levelSq (3 * θ) r from by
      rw [show 2 * θ = 3 * θ - θ by ring]
      exact radial_lower_gap hθ (by linarith) (by dsimp [θ]; linarith)
        ((Real.cos_le_one θ).trans hr₁)), hUpper.trans_eq hAt⟩

theorem nonagon_two_levels_new (r : ℝ) (hr₁ : 1 ≤ r)
    (hr : r < Real.cos (Real.pi / 9) / Real.cos (2 * (Real.pi / 9))) :
    let θ := Real.pi / 9
    (0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ)) ∧
    (chordSq (2 * θ) < levelSq (3 * θ) r ∧ levelSq (3 * θ) r < chordSq (4 * θ)) := by
  let θ := Real.pi / 9
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < 7 / 20 := by dsimp [θ]; linarith [Real.pi_lt_d2]
  have hπ := Real.pi_pos
  have hcos : 15 / 16 < Real.cos θ := by
    have hh := mul_pos (sub_pos.mpr hθ') (show 0 < (7 / 20) + θ by linarith)
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hCos : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc : (1 / 2 : ℝ) < Real.cos (2 * θ) := by
    rw [hCos]
    have hh := mul_pos (sub_pos.mpr hcos) (show 0 < Real.cos θ + 15 / 16 by linarith)
    nlinarith
  have hu : Real.cos θ / Real.cos (2 * θ) < (5 / 4 : ℝ) := by
    apply (div_lt_iff₀ (show 0 < Real.cos (2 * θ) by linarith)).2
    rw [hCos]
    have hh := mul_pos (sub_pos.mpr hcos)
      (show 0 < 10 * (Real.cos θ + 15 / 16) - 4 by linarith)
    nlinarith
  have hcos3 : Real.cos (3 * θ) = 1 / 2 := by
    rw [show 3 * θ = Real.pi / 3 by dsimp [θ]; ring, Real.cos_pi_div_three]
  have hcos4 : Real.cos (4 * θ) < (1 / 4 : ℝ) := by
    rw [show 4 * θ = -(Real.pi / 18) + Real.pi / 2 by dsimp [θ]; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_neg]
    nlinarith [Real.sin_le (x := Real.pi / 18) (by positivity), Real.pi_lt_d2]
  have hUpper := levelSq_mono (β := 3 * θ) (r := r) (s := 5 / 4)
    (by linarith) (hr.trans hu).le
  have hUpper' : levelSq (3 * θ) r < chordSq (4 * θ) := by
    unfold levelSq at hUpper ⊢
    unfold chordSq
    rw [hcos3] at hUpper ⊢
    linarith
  change (0 < levelSq θ r ∧ levelSq θ r < chordSq (2 * θ)) ∧
    (chordSq (2 * θ) < levelSq (3 * θ) r ∧ levelSq (3 * θ) r < chordSq (4 * θ))
  exact ⟨first_level_outer_gap hθ (by dsimp [θ]; linarith) hc hr₁ hr.le,
    (show chordSq (2 * θ) < levelSq (3 * θ) r from by
      rw [show 2 * θ = 3 * θ - θ by ring]
      exact radial_lower_gap hθ (by linarith) (by dsimp [θ]; linarith)
        ((Real.cos_le_one θ).trans hr₁)), hUpper'⟩


end
end FishburnAxialScalar

#print axioms FishburnAxialScalar.sin_theta_le_sin_beta
#print axioms FishburnAxialScalar.interior_radial_gap
#print axioms FishburnAxialScalar.level_sq
#print axioms FishburnAxialScalar.chord_sq
#print axioms FishburnAxialScalar.radial_displacement
#print axioms FishburnAxialScalar.cos_gap_lower
#print axioms FishburnAxialScalar.chord_gap_of_range
#print axioms FishburnAxialScalar.radial_upper_gap
#print axioms FishburnAxialScalar.outer_radial_gap
#print axioms FishburnAxialScalar.pentagon_one_level_new
#print axioms FishburnAxialScalar.radial_lower_gap
#print axioms FishburnAxialScalar.chordSq_two_theta
#print axioms FishburnAxialScalar.first_level_outer_gap
#print axioms FishburnAxialScalar.heptagon_two_levels_new
#print axioms FishburnAxialScalar.nonagon_two_levels_new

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


theorem newPins_stable_reflect (S : Finset ℂ) (x : ℂ) (R : ℝ)
    (hReg : regularRootPolygon S) (hR : 0 < R)
    (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    stable (newPins S x) (reflect x) := by
  intro z hz
  obtain ⟨hzS, hzN⟩ := Finset.mem_filter.mp hz
  have hRe := hAx z hzS
  have he : dist (reflect x z) x = dist z x :=
    (same_circle_equal_distance_iff hx₀ (reflect_normSq hx₀ z)).mpr (Or.inr rfl)
  rw [newPins, Finset.mem_filter]
  refine ⟨hRe, ?_⟩
  rwa [pinLevels_eq_of_regular S z (reflect x z) R hReg hzS hRe hR hS,
    dist_comm x (reflect x z), he, dist_comm z x]

theorem newPins_axial_fiber (S : Finset ℂ) (x z : ℂ) (R : ℝ)
    (hReg : regularRootPolygon S) (hR : 0 < R)
    (hx₀ : x ≠ 0) (hAx : stable S (reflect x))
    (hS : ∀ w ∈ S, Complex.normSq w = R ^ 2) (hz : z ∈ newPins S x) :
    distanceFiber (newPins S x) x (dist z x) = pairOrbit (reflect x) z := by
  have hs := newPins_stable_reflect S x R hReg hR hx₀ hAx hS
  ext w
  change w ∈ (newPins S x).filter (fun u => dist u x = dist z x) ↔ w ∈ {z, reflect x z}
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, he⟩
    exact (same_circle_equal_distance_iff hx₀
      ((hS w (Finset.mem_filter.mp hw).1).trans (hS z (Finset.mem_filter.mp hz).1).symm)).mp he
  · rintro (rfl | rfl)
    · exact ⟨hz, rfl⟩
    · exact ⟨hs z hz, (same_circle_equal_distance_iff hx₀ (reflect_normSq hx₀ z)).mpr (Or.inr rfl)⟩

theorem newPins_axial_card (S : Finset ℂ) (x p : ℂ) (R : ℝ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hx₀ : x ≠ 0)
    (hAx : stable S (reflect x)) (hS : ∀ w ∈ S, Complex.normSq w = R ^ 2)
    (hp : ∀ z ∈ S, reflect x z = z ↔ z = p) :
    (newPins S x).card + (if p ∈ newPins S x then 1 else 0) =
      2 * ((newPins S x).image (fun z => dist z x)).card := by
  let N := newPins S x
  let L := N.image (fun z => dist z x)
  have hFiber (d : ℝ) (hd : d ∈ L) :
      (distanceFiber N x d).card + (if p ∈ N ∧ dist p x = d then 1 else 0) = 2 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    rw [newPins_axial_fiber S x z R hReg hR hx₀ hAx hS hz]
    have hzS := (Finset.mem_filter.mp hz).1
    by_cases he : z = p
    · subst z
      simp [pairOrbit, (hp _ hzS).mpr rfl, hz, N]
    · have hNe : reflect x z ≠ z := fun h => he ((hp _ hzS).mp h)
      have hNo : ¬(p ∈ N ∧ dist p x = dist z x) := by
        rintro ⟨hpN, hDP⟩
        have hpS := (Finset.mem_filter.mp hpN).1
        have he' := (same_circle_equal_distance_iff hx₀
          ((hS z hzS).trans (hS p hpS).symm)).mp hDP.symm
        rw [(hp p hpS).mpr rfl, or_self] at he'
        exact he he'
      simp [pairOrbit, Ne.symm hNe, hNo]
  have hResult := Finset.sum_congr rfl hFiber
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hResult
  change (∑ d ∈ L, (distanceFiber N x d).card) +
    (∑ d ∈ L, if p ∈ N ∧ dist p x = d then (1 : ℕ) else 0) = L.card * 2 at hResult
  rw [Nat.mul_comm L.card] at hResult
  have hTotal : N.card = ∑ d ∈ L, (distanceFiber N x d).card :=
    Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem (fun w => dist w x) hz)
  have hFlag : (∑ d ∈ L, if p ∈ N ∧ dist p x = d then (1 : ℕ) else 0) =
      (if p ∈ N then 1 else 0) := by
    by_cases hpN : p ∈ N
    · have hP : dist p x ∈ L := Finset.mem_image_of_mem _ hpN
      have hF : L.filter (fun d => p ∈ N ∧ dist p x = d) = {dist p x} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton, hpN, true_and]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hP, h.symm⟩⟩
      rw [← Finset.sum_filter, hF]
      simp [hpN]
    · simp [hpN]
  change N.card + (if p ∈ N then 1 else 0) = 2 * L.card
  rwa [← hTotal, hFlag] at hResult

theorem regular_axial_unique_fixed (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hR : 0 < R) (hm : S.card = 2 * h + 1) (hx₀ : x ≠ 0)
    (hAx : stable S (reflect x)) (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    ∃ p ∈ S, ∀ z ∈ S, reflect x z = z ↔ z = p := by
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
  have hf := circle_reflect_fixed_card_one S p R hp'.1 hR (by omega) hS (hFlip ▸ hAx)
  refine ⟨p, hp'.1, ?_⟩
  intro z hz
  rw [hFlip]
  refine ⟨fun h => ?_, fun h => by subst z; exact reflect_self hp₀⟩
  have hzp : z ∈ S.filter (fun w => reflect p w = w) := Finset.mem_filter.mpr ⟨hz, h⟩
  have hpp : p ∈ S.filter (fun w => reflect p w = w) :=
    Finset.mem_filter.mpr ⟨hp'.1, reflect_self hp₀⟩
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hf
  rw [hq, Finset.mem_singleton] at hzp hpp
  exact hzp.trans hpp.symm

theorem regular_axial_new_levels_count (S : Finset ℂ) (x : ℂ) (R : ℝ) (h : ℕ)
    (hReg : regularRootPolygon S) (hR : 0 < R) (hm : S.card = 2 * h + 1)
    (hx₀ : x ≠ 0) (hAx : stable S (reflect x)) (hS : ∀ z ∈ S, Complex.normSq z = R ^ 2) :
    ∃ p ∈ S, (newPins S x).card + (if p ∈ newPins S x then 1 else 0) =
      2 * ((newPins S x).image (fun z => dist z x)).card := by
  obtain ⟨p, hp, hF⟩ := regular_axial_unique_fixed S x R h hR hm hx₀ hAx hS
  exact ⟨p, hp, newPins_axial_card S x p R hReg hR hx₀ hAx hS hF⟩


def axialRay (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

theorem axialRay_exp (t : ℝ) : axialRay t = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [axialRay, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero,
    zero_add, add_zero, mul_one]

theorem axialRay_pow (t : ℝ) (m : ℕ) :
    axialRay t ^ m = axialRay ((m : ℝ) * t) := by
  rw [axialRay_exp, axialRay_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem axialRay_pi : axialRay Real.pi = -1 := by
  apply Complex.ext <;> simp [axialRay, Complex.neg_re, Complex.neg_im]

theorem axialRay_zero : axialRay 0 = 1 := by
  apply Complex.ext <;> simp [axialRay]

theorem axialRay_midpoint (t : ℝ) :
    (1 / 2 : ℝ) • axialRay t + (1 / 2 : ℝ) • axialRay (-t) = (Real.cos t : ℂ) := by
  apply Complex.ext <;> simp only [axialRay, Complex.real_smul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg, Real.sin_neg,
    zero_mul, mul_zero, sub_zero, add_zero] <;> ring

theorem axialRay_nat_pi (j : ℕ) : axialRay ((j : ℝ) * Real.pi) = (-1 : ℂ) ^ j :=
  (axialRay_pow Real.pi j).symm.trans (by rw [axialRay_pi])

theorem reflect_real_eq_star {r : ℝ} (hr : 0 < r) (z : ℂ) :
    reflect (r : ℂ) z = star z := by
  rw [reflect_eq_anti (by exact_mod_cast hr.ne')]
  unfold anti
  rw [show star (r : ℂ) = (r : ℂ) by rw [Complex.star_def, Complex.conj_ofReal],
    div_self (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0), one_mul]

theorem unit_real_reflect_fixed {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hn : Complex.normSq z = 1) (hf : reflect (r : ℂ) z = z) :
    z = 1 ∨ z = -1 := by
  rw [reflect_real_eq_star hr, Complex.star_def] at hf
  have him := congrArg Complex.im hf
  rw [Complex.conj_im] at him
  have hi : z.im = 0 := by linarith
  rw [Complex.normSq_apply, hi] at hn
  have he : z.re ^ 2 = (1 : ℝ) ^ 2 := by nlinarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
  · left; exact Complex.ext h (by simp [hi])
  · right; apply Complex.ext <;> simp [Complex.neg_re, Complex.neg_im, h, hi]

def allExtreme (V : Finset ℂ) : Prop :=
  ∀ z ∈ V, z ∉ convexHull ℝ (↑(V.erase z) : Set ℂ)

theorem axialHull_midpoint {A : Set ℂ} {t : ℝ} (hp : axialRay t ∈ A) (hm : axialRay (-t) ∈ A) :
    (Real.cos t : ℂ) ∈ convexHull ℝ A := by
  rw [← axialRay_midpoint]
  exact convex_convexHull ℝ A (subset_convexHull ℝ A hp) (subset_convexHull ℝ A hm)
    (by norm_num) (by norm_num) (by norm_num)

theorem axialHull_real_bracket {A : Set ℂ} {l r u : ℝ}
    (hl : (l : ℂ) ∈ convexHull ℝ A) (hu : (u : ℂ) ∈ convexHull ℝ A)
    (hlr : l ≤ r) (hru : r ≤ u) : (r : ℂ) ∈ convexHull ℝ A := by
  by_cases h : l = u
  · have he : r = l := by linarith
    rwa [he]
  · have hGap : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hlr.trans hru) h)
    let a := (u-r)/(u-l)
    let b := (r-l)/(u-l)
    have ha : 0 ≤ a := div_nonneg (by linarith) hGap.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hGap.le
    have hs : a + b = 1 := by dsimp [a, b]; field_simp
    have hh := convex_convexHull ℝ A hl hu ha hb hs
    have he : a • (l : ℂ) + b • (u : ℂ) = (r : ℂ) := by
      have hReal : a*l + b*u = r := by dsimp [a, b]; field_simp; ring
      apply Complex.ext <;>
        simp [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hReal]
    rwa [he] at hh

theorem root_polygon_of_real_member (S : Finset ℂ) {p : ℂ}
    (hReg : regularRootPolygon S) (hp : p ∈ S) (z : ℂ) :
    z ∈ S ↔ z ^ S.card = p ^ S.card := by
  obtain ⟨a, ha, hRoot⟩ := hReg
  rw [(hRoot p).mp hp]
  exact hRoot z

theorem vertex_ray_contradicts_extreme (S : Finset ℂ) (r : ℝ) (h : ℕ)
    (hPos : 1 ≤ h) (hm : S.card = 2*h+1) (hr : 0 < r)
    (hReg : regularRootPolygon S) (hp : (1 : ℂ) ∈ S) (hx : (r : ℂ) ∉ S)
    (hE : allExtreme (insert (r : ℂ) S)) : False := by
  let θ : ℝ := Real.pi / (S.card : ℝ)
  let t := Real.pi - θ
  have hM : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 3 ≤ S.card by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθM : (S.card : ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hθ₂ : θ < Real.pi / 2 := by
    have he : 0 ≤ ((S.card : ℝ) - 3)*θ := mul_nonneg (by linarith) hθ.le
    nlinarith only [hθ, hθM, he]
  have ht : (S.card : ℝ) * t = ((2*h : ℕ) : ℝ) * Real.pi := by
    dsimp [t]
    rw [mul_sub, hθM, hm]
    push_cast
    ring
  have ht' : (S.card : ℝ) * (-t) = ((2*h : ℕ) : ℝ) * Real.pi * (-1) := by
    rw [mul_neg, ht]; ring
  have hvp : axialRay t ∈ S := (root_polygon_of_real_member S hReg hp _).mpr
    (by rw [axialRay_pow, ht, axialRay_nat_pi, pow_mul]; simp)
  have hvm : axialRay (-t) ∈ S := (root_polygon_of_real_member S hReg hp _).mpr (by
    rw [axialRay_pow, ht']
    simp only [mul_neg, mul_one]
    have w : axialRay (((2*h : ℕ) : ℝ) * Real.pi) = 1 := by
      rw [axialRay_nat_pi, pow_mul]; norm_num
    have wR := congrArg Complex.re w
    have wI := congrArg Complex.im w
    simp only [axialRay, Complex.one_re, Complex.one_im] at wR wI
    rw [one_pow]
    apply Complex.ext <;> simp only [axialRay, Complex.one_re, Complex.one_im, Real.cos_neg,
      Real.sin_neg, wR, wI, neg_zero])
  have htc : Real.cos t < 0 := by
    dsimp [t]
    rw [Real.cos_pi_sub]
    exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₂⟩)
  by_cases hr1 : r ≤ 1
  · have hNew := hE (r : ℂ) (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hx] at hNew
    have hMid := axialHull_midpoint (A := (↑S : Set ℂ)) hvp hvm
    exact hNew (axialHull_real_bracket hMid (subset_convexHull ℝ _ hp) (by linarith) hr1)
  · have hNew := hE (1 : ℂ) (Finset.mem_insert_of_mem hp)
    have hrNe : (r : ℂ) ≠ 1 := fun he => hx (he ▸ hp)
    have hVpNe : axialRay t ≠ 1 := by
      intro he; have he' := congrArg Complex.re he
      simp [axialRay] at he'
      linarith
    have hVmNe : axialRay (-t) ≠ 1 := by
      intro he; have he' := congrArg Complex.re he
      simp [axialRay, Real.cos_neg] at he'
      linarith
    have hMid := axialHull_midpoint (A := (↑((insert (r : ℂ) S).erase 1) : Set ℂ))
      (Finset.mem_erase.mpr ⟨hVpNe, Finset.mem_insert_of_mem hvp⟩)
      (Finset.mem_erase.mpr ⟨hVmNe, Finset.mem_insert_of_mem hvm⟩)
    have hxM : (r : ℂ) ∈ (↑((insert (r : ℂ) S).erase 1) : Set ℂ) :=
      Finset.mem_erase.mpr ⟨hrNe, Finset.mem_insert_self _ _⟩
    exact hNew (axialHull_real_bracket hMid (subset_convexHull ℝ _ hxM) (by linarith) (by linarith))


theorem axialRay_dot (s t : ℝ) : dot (axialRay s) (axialRay t) = Real.cos (s-t) := by
  simp [dot, axialRay, Real.cos_sub]

theorem axialHull_three {A : Set ℂ} {a b c : ℝ} {x y z : ℂ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) :
    a • x + b • y + c • z ∈ convexHull ℝ A := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let v : Fin 3 → ℂ := ![x,y,z]
  have hw₀ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp_all [w]
  have hw₁ : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three, hs]
  have hv : ∀ i ∈ (Finset.univ : Finset (Fin 3)), v i ∈ convexHull ℝ A := by
    intro i _
    have hx' := subset_convexHull ℝ A hx
    have hy' := subset_convexHull ℝ A hy
    have hz' := subset_convexHull ℝ A hz
    fin_cases i <;> simp_all [v]
  have hh := (convex_convexHull ℝ A).sum_mem hw₀ hw₁ hv
  simpa [w,v,Fin.sum_univ_three,add_assoc] using hh

theorem axial_adjacent_corner_cutoff {A : Set ℂ} {θ r : ℝ}
    (hθ : 0 < θ) (hTop : 3*θ < Real.pi) (hCos : 0 < Real.cos (2*θ))
    (hr : Real.cos θ < r)
    (hx : (r : ℂ) ∈ A) (hu : axialRay (-θ) ∈ A) (hv : axialRay (3*θ) ∈ A)
    (hp : axialRay θ ∉ convexHull ℝ A) : r < Real.cos θ / Real.cos (2*θ) := by
  by_contra! hR
  have hOutside : Real.cos θ ≤ r * Real.cos (2*θ) := (div_le_iff₀ hCos).mp hR
  have hcos3 : Real.cos (3*θ) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le hTop.le (by linarith)
  let p := axialRay θ
  let u := axialRay (-θ)
  let v := axialRay (3*θ)
  let n := axialRay (2*θ)
  let a := (r * Real.cos (2*θ) - Real.cos θ)/(Real.cos (3*θ)-Real.cos θ)
  let b := (r - Real.cos θ)/(Real.cos (3*θ)-Real.cos θ)
  have hden : Real.cos (3*θ)-Real.cos θ ≠ 0 := (sub_neg.mpr hcos3).ne
  have ha : a ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hOutside) (sub_nonpos.mpr hcos3.le)
  have hb : b ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.le) (sub_nonpos.mpr hcos3.le)
  have haMul : a * (Real.cos (3*θ)-Real.cos θ) = r * Real.cos (2*θ)-Real.cos θ :=
    div_mul_cancel₀ _ hden
  have hbMul : b * (Real.cos (3*θ)-Real.cos θ) = r - Real.cos θ :=
    div_mul_cancel₀ _ hden
  have hnP : dot n p = Real.cos θ := by
    simp only [n,p,axialRay_dot, show 2*θ-θ = θ by ring]
  have hnU : dot n u = Real.cos (3*θ) := by
    simp only [n,u,axialRay_dot, show 2*θ-(-θ) = 3*θ by ring]
  have hnV : dot n v = Real.cos θ := by
    simp only [n,v,axialRay_dot, show 2*θ-3*θ = -θ by ring, Real.cos_neg]
  have hnX : dot n (r : ℂ) = r * Real.cos (2*θ) := by
    simp [dot, n, axialRay]; ring
  have hLinDot : dot n ((r : ℂ)-p) = dot n (a • (u-p)+b • (v-p)) := by
    have hAdd (q s : ℂ) : dot n (q+s) = dot n q + dot n s := by
      simp [dot, Complex.add_re, Complex.add_im]; ring
    rw [dot_sub, hAdd, Complex.real_smul, Complex.real_smul, dot_ofReal_mul, dot_ofReal_mul,
      dot_sub, dot_sub, hnP, hnU, hnV, hnX, haMul, sub_self, mul_zero, add_zero]
  have hLinRe : ((r : ℂ)-p).re = (a • (u-p)+b • (v-p)).re := by
    simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, p,u,v,axialRay,Real.cos_neg,
      sub_self,mul_zero,zero_add]
    exact hbMul.symm
  have hnIm : n.im ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2*θ) (by linarith)).ne'
  have hLin : (r : ℂ)-p = a • (u-p)+b • (v-p) := by
    apply Complex.ext hLinRe
    unfold dot at hLinDot
    rw [hLinRe, add_right_inj] at hLinDot
    exact mul_left_cancel₀ hnIm hLinDot
  let k := 1-a-b
  have hk : 0 < k := by dsimp [k]; linarith
  let d := 1/k
  let e := -a/k
  let f := -b/k
  have hd : 0 ≤ d := div_nonneg (by norm_num) hk.le
  have he : 0 ≤ e := div_nonneg (by linarith) hk.le
  have hf : 0 ≤ f := div_nonneg (by linarith) hk.le
  have hs : d+e+f = 1 := by dsimp [d,e,f,k] at *; field_simp; ring
  have hForm : (k : ℂ)*p = (r : ℂ) - (a : ℂ)*u - (b : ℂ)*v := by
    simp only [Complex.real_smul] at hLin
    push_cast [k]
    linear_combination -hLin
  have hForm' : d • (r : ℂ) + e • u + f • v = p := by
    apply (mul_left_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne'))
    rw [hForm]
    simp only [Complex.real_smul, mul_add, ← mul_assoc]
    have hdk : k*d = 1 := by dsimp [d]; field_simp
    have hek : k*e = -a := by dsimp [e]; field_simp; ring
    have hfk : k*f = -b := by dsimp [f]; field_simp; ring
    push_cast [← Complex.ofReal_mul, hdk, hek, hfk]
    ring
  have hCert := axialHull_three hx hu hv hd he hf hs
  rw [hForm'] at hCert
  exact hp hCert


theorem axial_midpoint_root_class (S : Finset ℂ) (r : ℝ) (h : ℕ)
    (hPos : 1 ≤ h) (hm : S.card = 2*h+1) (hr : 0 < r)
    (hReg : regularRootPolygon S) (hx : (r : ℂ) ∉ S)
    (hAx : stable S (reflect (r : ℂ)))
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hE : allExtreme (insert (r : ℂ) S)) :
    (-1 : ℂ) ∈ S ∧ ∀ z : ℂ, z ∈ S ↔ z ^ S.card = -1 := by
  have hx₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hS' : ∀ z ∈ S, Complex.normSq z = (1:ℝ)^2 := by simpa using hS
  obtain ⟨p, hp, hF⟩ := regular_axial_unique_fixed S (r : ℂ) 1 h (by norm_num) hm hx₀ hAx hS'
  have hf := (hF p hp).mpr rfl
  rcases unit_real_reflect_fixed hr (hS p hp) hf with he | he
  · subst p
    exact (vertex_ray_contradicts_extreme S r h hPos hm hr hReg hp hx hE).elim
  · subst p
    refine ⟨hp, ?_⟩
    intro z
    have he : (-1 : ℂ) ^ S.card = -1 := by
      rw [hm, pow_succ, pow_mul]
      simp
    rw [root_polygon_of_real_member S hReg hp, he]

theorem axial_midpoint_odd_rays (S : Finset ℂ) (h : ℕ)
    (hm : S.card = 2*h+1) (hRoot : ∀ z : ℂ, z ∈ S ↔ z ^ S.card = -1)
    (j : ℕ) :
    let θ := Real.pi / (S.card : ℝ)
    axialRay (((2*j+1 : ℕ) : ℝ) * θ) ∈ S ∧ axialRay (-(((2*j+1 : ℕ) : ℝ) * θ)) ∈ S := by
  dsimp
  let θ := Real.pi / (S.card : ℝ)
  let k : ℕ := 2*j+1
  have hm₀ : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  have hθM : (S.card : ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have he : (S.card : ℝ) * ((k : ℝ)*θ) = (k : ℝ)*Real.pi := calc
    _ = (k : ℝ)*((S.card : ℝ)*θ) := by ring
    _ = _ := by rw [hθM]
  have hNeg : axialRay (-((k : ℝ)*Real.pi)) = -1 := by
    have hPos' : axialRay ((k : ℝ)*Real.pi) = -1 := by
      rw [axialRay_nat_pi]; dsimp [k]; rw [pow_succ, pow_mul]; simp
    have hRe := congrArg Complex.re hPos'
    have hIm := congrArg Complex.im hPos'
    simp [axialRay, Complex.neg_re, Complex.neg_im] at hRe hIm
    apply Complex.ext <;> simp [axialRay, Complex.neg_re, Complex.neg_im, Real.cos_neg,
      Real.sin_neg, hRe, hIm]
  change axialRay ((k : ℝ)*θ) ∈ S ∧ axialRay (-((k : ℝ)*θ)) ∈ S
  constructor
  · rw [hRoot, axialRay_pow, he, axialRay_nat_pi]
    dsimp [k]; rw [pow_succ, pow_mul]; simp
  · rw [hRoot, axialRay_pow, mul_neg, he, hNeg]

theorem axial_midpoint_convex_range (S : Finset ℂ) (r : ℝ) (h : ℕ)
    (hPos : 2 ≤ h) (hm : S.card = 2*h+1) (hr : 0 < r)
    (hReg : regularRootPolygon S) (hx : (r : ℂ) ∉ S)
    (hAx : stable S (reflect (r : ℂ)))
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hE : allExtreme (insert (r : ℂ) S)) :
    let θ := Real.pi / (S.card : ℝ)
    (∀ z : ℂ, z ∈ S ↔ z ^ S.card = -1) ∧
       Real.cos θ < r ∧ r < Real.cos θ / Real.cos (2*θ) := by
  dsimp
  let θ := Real.pi / (S.card : ℝ)
  have hM : (5 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 5 ≤ S.card by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθM : (S.card : ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hθ₅ : 5*θ ≤ Real.pi := by
    have he : 0 ≤ ((S.card : ℝ)-5)*θ := mul_nonneg (by linarith) hθ.le
    nlinarith only [hθM,he]
  have hTop : 3*θ < Real.pi := by linarith
  have hCos : 0 < Real.cos (2*θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨hMinus, hRoot⟩ := axial_midpoint_root_class S r h (by omega) hm hr hReg hx hAx hS hE
  have hp : axialRay θ ∈ S := by simpa [θ] using (axial_midpoint_odd_rays S h hm hRoot 0).1
  have hu : axialRay (-θ) ∈ S := by simpa [θ] using (axial_midpoint_odd_rays S h hm hRoot 0).2
  have hv : axialRay (3*θ) ∈ S := by simpa [θ] using (axial_midpoint_odd_rays S h hm hRoot 1).1
  have hr₁ : Real.cos θ < r := by
    by_contra! hh
    have hxE := hE (r : ℂ) (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hx] at hxE
    have hMid := axialHull_midpoint (A := (↑S : Set ℂ)) hp hu
    have hNeg : ((-1 : ℝ) : ℂ) ∈ (↑S : Set ℂ) := by simpa using hMinus
    exact hxE (axialHull_real_bracket (subset_convexHull ℝ _ hNeg) hMid (by linarith) hh)
  have hUp : r < Real.cos θ / Real.cos (2*θ) := by
    let A : Set ℂ := ↑((insert (r : ℂ) S).erase (axialRay θ))
    have hxA : (r : ℂ) ∈ A :=
      Finset.mem_erase.mpr ⟨fun he => hx (he ▸ hp), Finset.mem_insert_self _ _⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
    have huA : axialRay (-θ) ∈ A := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem hu⟩
      intro he
      have hh := congrArg Complex.im he
      simp [axialRay, Real.sin_neg] at hh
      linarith
    have hvA : axialRay (3*θ) ∈ A := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem hv⟩
      intro he
      have hh := congrArg Complex.re he
      simp [axialRay] at hh
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le hTop.le (show θ < 3*θ by linarith)
      linarith
    exact axial_adjacent_corner_cutoff hθ hTop hCos hr₁ hxA huA hvA
      (hE (axialRay θ) (Finset.mem_insert_of_mem hp))
  exact ⟨hRoot, hr₁, hUp⟩


def oldAxialSq (θ : ℝ) (j : ℕ) : ℝ := 2 - 2 * Real.cos (2*(j : ℝ)*θ)

theorem axialRay_normSq (t : ℝ) : Complex.normSq (axialRay t) = 1 := by
  simp only [axialRay, Complex.normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem axialRay_dist_sq (s t : ℝ) :
    dist (axialRay s) (axialRay t)^2 = 2 - 2 * Real.cos (s-t) := by
  rw [dist_sq_expand, axialRay_normSq, axialRay_normSq, axialRay_dot]
  rw [Real.cos_sub, Real.cos_sub]
  ring

theorem axialRay_to_real_dist_sq (t r : ℝ) :
    dist (axialRay t) (r : ℂ)^2 = 1 + r^2 - 2*r*Real.cos t := by
  rw [dist_sq_expand, axialRay_normSq, Complex.normSq_ofReal]
  simp [dot, axialRay]; ring

theorem oldAxialSq_strictMonoOn (θ : ℝ) (h : ℕ) (hθ : 0 < θ) (hTop : 2*(h:ℝ)*θ ≤ Real.pi) :
    StrictMonoOn (oldAxialSq θ) (↑(Finset.Icc 0 h) : Set ℕ) := by
  intro j hj k hk hjk
  have hk' := (Finset.mem_Icc.mp hk).2
  have hθ2 : 0 < 2*θ := by positivity
  have hJ : (j:ℝ) < (k:ℝ) := by exact_mod_cast hjk
  have hK : (k:ℝ) ≤ (h:ℝ) := by exact_mod_cast hk'
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2*(j:ℝ)*θ by positivity)
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) hθ.le) hTop)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hJ (by norm_num)) hθ)
  unfold oldAxialSq
  linarith

theorem axial_exact_squared_old_levels (S : Finset ℂ) (h : ℕ) (q : ℂ)
    (hm : S.card = 2*h+1) (hReg : regularRootPolygon S) (hQ : q ∈ S)
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hRoot : ∀ z : ℂ, z ∈ S ↔ z ^ S.card = -1) :
    let θ := Real.pi / (S.card : ℝ)
    (pinLevels S q).image (fun d => d^2) = (Finset.Icc 1 h).image (oldAxialSq θ) := by
  dsimp
  let θ : ℝ := Real.pi / (S.card : ℝ)
  have hS' : ∀ z ∈ S, Complex.normSq z = (1:ℝ)^2 := by simpa using hS
  have hM : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos hM
  have hθM : (S.card : ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hM' : (S.card : ℝ) = 2*(h:ℝ)+1 := by exact_mod_cast hm
  have hT : 2*(h:ℝ)*θ ≤ Real.pi := by nlinarith only [hθM, hM', hθ]
  have hMon := oldAxialSq_strictMonoOn θ h hθ hT
  let p := axialRay θ
  have hp : p ∈ S := by simpa [p, θ] using (axial_midpoint_odd_rays S h hm hRoot 0).1
  rw [pinLevels_eq_of_regular S p q 1 hReg hp hQ (by norm_num) hS']
  change (pinLevels S p).image (fun d => d^2) = (Finset.Icc 1 h).image (oldAxialSq θ)
  have hCardP : (pinLevels S p).card = h := by
    rw [pinLevels_card, regular_every_pin_minimal S p 1 h hReg hp (by norm_num) hm hS']
  have hCardOld : ((Finset.Icc 1 h).image (oldAxialSq θ)).card = h := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · apply hMon.injOn.mono
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    let w := axialRay (((2*j+1 : ℕ) : ℝ)*θ)
    have hw : w ∈ S := (axial_midpoint_odd_rays S h hm hRoot j).1
    have hDist : dist w p ^ 2 = oldAxialSq θ j := by
      dsimp [w,p]
      rw [axialRay_dist_sq,oldAxialSq]
      push_cast
      ring_nf
    have hNe : w ≠ p := by
      intro hE
      rw [hE, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hDist
      have hmj := Finset.mem_Icc.mp hj
      have hLt := hMon (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : 0 ∈ Finset.Icc 0 h)
        (Finset.mem_Icc.mpr ⟨by omega, hmj.2⟩ : j ∈ Finset.Icc 0 h) (show 0 < j by omega)
      simp [oldAxialSq] at hLt
      unfold oldAxialSq at hDist
      linarith
    have hdP : dist w p ∈ pinLevels S p := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hNe, hw⟩)
    exact hDist ▸ Finset.mem_image_of_mem (fun d : ℝ => d^2) hdP
  · rw [hCardOld, ← hCardP]
    exact Finset.card_image_le


def pairedAxialSq (θ r : ℝ) (j : ℕ) : ℝ :=
  1+r^2-2*r*Real.cos (((2*j+1 : ℕ) : ℝ)*θ)

theorem axial_squared_gap_not_mem {θ v : ℝ} {h j : ℕ}
    (hθ : 0 < θ) (hTop : 2*(h:ℝ)*θ ≤ Real.pi) (hj : j < h)
    (hl : oldAxialSq θ j < v) (hu : v < oldAxialSq θ (j+1)) :
    v ∉ (Finset.Icc 1 h).image (oldAxialSq θ) := by
  have hMon := oldAxialSq_strictMonoOn θ h hθ hTop
  intro hv
  obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hv
  have hj' : j ∈ (↑(Finset.Icc 0 h) : Set ℕ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj'' : j+1 ∈ (↑(Finset.Icc 0 h) : Set ℕ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hk' : k ∈ (↑(Finset.Icc 0 h) : Set ℕ) :=
    Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hk).2⟩
  by_cases he : k ≤ j
  · have hh := hMon.monotoneOn hk' hj' he
    linarith
  · have hh := hMon.monotoneOn hj'' hk' (by omega : j+1 ≤ k)
    linarith

theorem axial_paired_points_actual_counts (S : Finset ℂ) (h : ℕ) (r : ℝ) (J : Finset ℕ)
    (hm : S.card = 2*h+1) (hReg : regularRootPolygon S) (_hr : 0 < r)
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hRoot : ∀ z : ℂ, z ∈ S ↔ z ^ S.card = -1)
    (hJ : J ⊆ Finset.range h)
    (hNew : ∀ j ∈ J, pairedAxialSq (Real.pi / (S.card : ℝ)) r j ∉
      (Finset.Icc 1 h).image (oldAxialSq (Real.pi / (S.card : ℝ)))) :
    2*J.card ≤ (newPins S (r : ℂ)).card ∧
    (1 < r → 2*J.card+1 ≤ (newPins S (r : ℂ)).card) := by
  let θ : ℝ := Real.pi / (S.card : ℝ)
  let f (j : ℕ) := axialRay (((2*j+1 : ℕ) : ℝ)*θ)
  let g (j : ℕ) := axialRay (-(((2*j+1 : ℕ) : ℝ)*θ))
  let N := newPins S (r : ℂ)
  have hM : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos hM
  have hθM : (S.card : ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hBounds (j : ℕ) (hj : j ∈ J) :
      0 < (((2*j+1 : ℕ) : ℝ)*θ) ∧ (((2*j+1 : ℕ) : ℝ)*θ) < Real.pi := by
    have hIdx := Finset.mem_range.mp (hJ hj)
    have hlt : ((2*j+1 : ℕ) : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 2*j+1 < S.card by omega)
    exact ⟨by positivity, (mul_lt_mul_of_pos_right hlt hθ).trans_eq hθM⟩
  have hfPos (j : ℕ) (hj : j ∈ J) : 0 < (f j).im :=
    Real.sin_pos_of_pos_of_lt_pi (hBounds j hj).1 (hBounds j hj).2
  have hgNeg (j : ℕ) (hj : j ∈ J) : (g j).im < 0 := by
    change Real.sin (-(((2*j+1 : ℕ) : ℝ)*θ)) < 0
    rw [Real.sin_neg]
    exact neg_neg_of_pos (hfPos j hj)
  have hfInj : Set.InjOn f (↑J : Set ℕ) := by
    have hh : StrictAntiOn (fun j => (f j).re) (↑J : Set ℕ) := by
      intro i hi j hj hij
      change Real.cos (((2*j+1 : ℕ) : ℝ)*θ) < Real.cos (((2*i+1 : ℕ) : ℝ)*θ)
      apply Real.cos_lt_cos_of_nonneg_of_le_pi (hBounds i hi).1.le (hBounds j hj).2.le
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show 2*i+1 < 2*j+1 by omega)) hθ
    intro i hi j hj he
    exact hh.injOn hi hj (congrArg Complex.re he)
  have hgInj : Set.InjOn g (↑J : Set ℕ) := by
    intro i hi j hj he
    apply hfInj hi hj
    apply Complex.ext
    · have hRe := congrArg Complex.re he
      simpa [f,g,axialRay,Real.cos_neg] using hRe
    · have hIm := congrArg Complex.im he
      simpa [f,g,axialRay,Real.sin_neg] using hIm
  have hfS (j : ℕ) : f j ∈ S := (axial_midpoint_odd_rays S h hm hRoot j).1
  have hgS (j : ℕ) : g j ∈ S := (axial_midpoint_odd_rays S h hm hRoot j).2
  have hfSq (j : ℕ) : dist (f j) (r : ℂ) ^ 2 = pairedAxialSq θ r j :=
    axialRay_to_real_dist_sq _ _
  have hgSq (j : ℕ) : dist (g j) (r : ℂ) ^ 2 = pairedAxialSq θ r j := by
    dsimp [g, pairedAxialSq]
    rw [axialRay_to_real_dist_sq, Real.cos_neg]
  have hSubF : J.image f ⊆ N := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨hfS j, ?_⟩
    intro hOld
    have hSq := Finset.mem_image_of_mem (fun d : ℝ => d^2) hOld
    dsimp only at hSq
    rw [dist_comm, hfSq, axial_exact_squared_old_levels S h (f j) hm hReg (hfS j) hS hRoot] at hSq
    exact hNew j hj hSq
  have hSubG : J.image g ⊆ N := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨hgS j, ?_⟩
    intro hOld
    have hSq := Finset.mem_image_of_mem (fun d : ℝ => d^2) hOld
    dsimp only at hSq
    rw [dist_comm, hgSq, axial_exact_squared_old_levels S h (g j) hm hReg (hgS j) hS hRoot] at hSq
    exact hNew j hj hSq
  have hDisj : Disjoint (J.image f) (J.image g) := by
    rw [Finset.disjoint_left]
    intro z hzf hzg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzf
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hzg
    have hE := congrArg Complex.im he
    linarith only [hE, hfPos i hi, hgNeg j hj]
  let W := J.image f ∪ J.image g
  have hW : W ⊆ N := Finset.union_subset hSubF hSubG
  have hWcard : W.card = 2*J.card := by
    dsimp only [W]
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hfInj,
      Finset.card_image_of_injOn hgInj, two_mul]
  refine ⟨by rw [← hWcard]; exact Finset.card_le_card hW, ?_⟩
  intro hR
  have hNo : (-1 : ℂ) ∉ W := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      have hh := congrArg Complex.im he
      simp [Complex.neg_im] at hh
      linarith only [hh,hfPos j hj]
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      have hh := congrArg Complex.im he
      simp [Complex.neg_im] at hh
      linarith only [hh,hgNeg j hj]
  have hp : (-1 : ℂ) ∈ S := (hRoot _).mpr (by rw [hm,pow_succ,pow_mul]; simp)
  have hNewP : (-1 : ℂ) ∈ N := by
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    intro hOld
    have hSq := Finset.mem_image_of_mem (fun d : ℝ => d^2) hOld
    rw [axial_exact_squared_old_levels S h (-1) hm hReg hp hS hRoot] at hSq
    obtain ⟨j, _, hjEq⟩ := Finset.mem_image.mp hSq
    have hD : dist (r : ℂ) (-1) ^ 2 = (r+1)^2 := by
      rw [dist_comm, ← axialRay_pi, axialRay_to_real_dist_sq, Real.cos_pi]; ring
    dsimp only at hjEq
    rw [hD] at hjEq
    unfold oldAxialSq at hjEq
    have hb := Real.neg_one_le_cos (2*(j:ℝ)*θ)
    have hs := mul_pos (show 0 < r-1 by linarith) (show 0 < r+3 by linarith)
    nlinarith only [hjEq,hb,hs]
  have hFinal := Finset.card_le_card (Finset.insert_subset hNewP hW)
  rw [Finset.card_insert_of_not_mem hNo, hWcard] at hFinal
  exact hFinal


theorem normalized_regular_axial_strict_of_candidates (S : Finset ℂ) (h : ℕ)
    (r : ℝ) (J : Finset ℕ) (hm : S.card = 2*h+1) (hReg : regularRootPolygon S)
    (hr : 0 < r) (hx : (r : ℂ) ∉ S) (hAx : stable S (reflect (r : ℂ)))
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hRoot : ∀ z : ℂ, z ∈ S ↔ z ^ S.card = -1) (hJ : J ⊆ Finset.range h)
    (hNew : ∀ j ∈ J, pairedAxialSq (Real.pi / (S.card : ℝ)) r j ∉
      (Finset.Icc 1 h).image (oldAxialSq (Real.pi / (S.card : ℝ))))
    (hEnough : h < 2*J.card ∨ (1 < r ∧ h ≤ 2*J.card)) :
    (S.card + 1).choose 2 < ∑ p ∈ insert (r : ℂ) S, pinnedCount (insert (r : ℂ) S) p := by
  have hS' : ∀ z ∈ S, Complex.normSq z = (1:ℝ)^2 := by simpa using hS
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply (regular_axial_fishburn_strict_iff_new S (r : ℂ) 1 h hReg (by norm_num)
    hm hx hr' hAx hS').mpr
  have hC := axial_paired_points_actual_counts S h r J hm hReg hr hS hRoot hJ hNew
  rcases hEnough with hE | ⟨hR, hE⟩
  · exact hE.trans_le hC.1
  · have hh := hC.2 hR
    omega

theorem axial_pair_gap_of_interior (S : Finset ℂ) (h : ℕ) (r : ℝ)
    (hm : S.card = 2*h+1)
    (hLower : Real.cos (Real.pi / (S.card : ℝ)) ≤ r) (hR : r ≤ 1) :
    ∀ j ∈ Finset.range h, pairedAxialSq (Real.pi / (S.card : ℝ)) r j ∉
      (Finset.Icc 1 h).image (oldAxialSq (Real.pi / (S.card : ℝ))) := by
  intro j hj
  let θ := Real.pi / (S.card : ℝ)
  let β := ((2*j+1 : ℕ) : ℝ)*θ
  have hj' := Finset.mem_range.mp hj
  have hθ : 0 < θ := div_pos Real.pi_pos (by exact_mod_cast (show 0 < S.card by omega))
  have hM : (S.card : ℝ)*θ = Real.pi := by
    dsimp [θ]
    rw [mul_div_cancel₀]
    exact_mod_cast (show S.card ≠ 0 by omega)
  have hT : 2*(h:ℝ)*θ ≤ Real.pi := by
    rw [← hM]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*h ≤ S.card by omega)) hθ.le
  have hβ : θ ≤ β := by
    dsimp [β]
    have hIdx : (1 : ℝ) ≤ ((2*j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*j+1 by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hIdx hθ.le
  have hSub : β-θ = 2*(j:ℝ)*θ := by dsimp [β]; push_cast; ring
  have hAdd : β+θ = 2*((j+1 : ℕ):ℝ)*θ := by dsimp [β]; push_cast; ring
  have hTop : β+θ ≤ Real.pi := by
    rw [hAdd]
    have hh : ((j+1 : ℕ):ℝ) ≤ (h:ℝ) := by exact_mod_cast (show j+1 ≤ h by omega)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hθ.le).trans hT
  have hG := FishburnAxialScalar.interior_radial_gap hθ hβ hTop hLower hR
  rw [hSub,hAdd] at hG
  exact axial_squared_gap_not_mem hθ hT hj' hG.1 hG.2

theorem normalized_regular_axial_interior_strict (S : Finset ℂ) (h : ℕ)
    (r : ℝ) (h₂ : 2 ≤ h) (hm : S.card = 2*h+1) (hReg : regularRootPolygon S)
    (hr : 0 < r) (hx : (r : ℂ) ∉ S) (hAx : stable S (reflect (r : ℂ)))
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hE : allExtreme (insert (r : ℂ) S)) (hI : r ≤ 1) :
    (S.card + 1).choose 2 < ∑ p ∈ insert (r : ℂ) S, pinnedCount (insert (r : ℂ) S) p := by
  have hh := axial_midpoint_convex_range S r h h₂ hm hr hReg hx hAx hS hE
  have hEnough : h < 2*(Finset.range h).card := by simp; omega
  exact normalized_regular_axial_strict_of_candidates S h r (Finset.range h)
    hm hReg hr hx hAx hS hh.1 (fun _ hz => hz)
    (axial_pair_gap_of_interior S h r hm hh.2.1.le hI) (Or.inl hEnough)

theorem axial_pair_gap_of_outer_large (S : Finset ℂ) (h : ℕ) (r : ℝ)
    (hm : S.card = 2*h+1) (hLarge : 5 ≤ h)
    (h₁ : 1 ≤ r)
    (hUpper : r < Real.cos (Real.pi / (S.card : ℝ)) / Real.cos (2*(Real.pi / (S.card : ℝ)))) :
    ∀ j ∈ Finset.range ((h+1)/2), pairedAxialSq (Real.pi / (S.card : ℝ)) r j ∉
      (Finset.Icc 1 h).image (oldAxialSq (Real.pi / (S.card : ℝ))) := by
  intro j hj
  let θ := Real.pi / (S.card : ℝ)
  let β := ((2*j+1 : ℕ) : ℝ)*θ
  have hθ : 0 < θ := div_pos Real.pi_pos (by exact_mod_cast (show 0 < S.card by omega))
  have hM : (S.card : ℝ)*θ = Real.pi := by
    dsimp [θ]
    rw [mul_div_cancel₀]
    exact_mod_cast (show S.card ≠ 0 by omega)
  have hm₁ : (11:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (show 11 ≤ S.card by omega)
  have hθ' : θ ≤ 2/7 := by
    have hp := Real.pi_lt_d4
    have hh := mul_le_mul_of_nonneg_right hm₁ hθ.le
    linarith
  have hj' := Finset.mem_range.mp hj
  have hjh : j < h := by omega
  have hβ : θ ≤ β := by
    dsimp [β]
    have hIdx : (1 : ℝ) ≤ ((2*j+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*j+1 by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hIdx hθ.le
  have hβ' : β ≤ Real.pi/2 := by
    have hh : 2 * ((2*j+1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (show 2*(2*j+1) ≤ S.card by omega)
    have he := mul_le_mul_of_nonneg_right hh hθ.le
    dsimp [β]
    nlinarith only [he,hM]
  have hT : 2*(h:ℝ)*θ ≤ Real.pi := by
    rw [← hM]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*h ≤ S.card by omega)) hθ.le
  have hG := FishburnAxialScalar.outer_radial_gap hθ hθ' hβ hβ' h₁ hUpper
  have hSub : β-θ = 2*(j:ℝ)*θ := by dsimp [β]; push_cast; ring
  have hAdd : β+θ = 2*((j+1 : ℕ):ℝ)*θ := by dsimp [β]; push_cast; ring
  have hA := FishburnAxialScalar.chord_nonneg (β := β-θ) (by linarith) (by linarith [Real.pi_pos])
  have hB := FishburnAxialScalar.chord_nonneg (β := β+θ) (by linarith) (by linarith [Real.pi_pos])
  have hD : 0 ≤ FishburnAxialScalar.level β r := norm_nonneg _
  have hL : FishburnAxialScalar.chord (β-θ)^2 < FishburnAxialScalar.level β r^2 := by
    exact pow_lt_pow_left₀ hG.1 hA (by decide)
  have hU : FishburnAxialScalar.level β r^2 < FishburnAxialScalar.chord (β+θ)^2 := by
    exact pow_lt_pow_left₀ hG.2 hD (by decide)
  rw [FishburnAxialScalar.chord_sq,FishburnAxialScalar.level_sq,hSub] at hL
  rw [FishburnAxialScalar.chord_sq,FishburnAxialScalar.level_sq,hAdd] at hU
  exact axial_squared_gap_not_mem hθ hT hjh hL hU

theorem normalized_regular_axial_large_strict (S : Finset ℂ) (h : ℕ)
    (r : ℝ) (hLarge : 5 ≤ h) (hm : S.card = 2*h+1) (hReg : regularRootPolygon S)
    (hr : 0 < r) (hx : (r : ℂ) ∉ S) (hAx : stable S (reflect (r : ℂ)))
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hE : allExtreme (insert (r : ℂ) S)) :
    (S.card + 1).choose 2 < ∑ p ∈ insert (r : ℂ) S, pinnedCount (insert (r : ℂ) S) p := by
  by_cases hr₁ : r ≤ 1
  · exact normalized_regular_axial_interior_strict S h r (by omega) hm hReg hr hx hAx hS hE hr₁
  · push_neg at hr₁
    let J := Finset.range ((h+1)/2)
    have hJ : J ⊆ Finset.range h := by
      intro j hj
      have hh := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    have hEnough : h ≤ 2*J.card := by simp [J]; omega
    have hh := axial_midpoint_convex_range S r h (by omega) hm hr hReg hx hAx hS hE
    exact normalized_regular_axial_strict_of_candidates S h r J
      hm hReg hr hx hAx hS hh.1 hJ
      (axial_pair_gap_of_outer_large S h r hm hLarge hr₁.le hh.2.2)
      (Or.inr ⟨hr₁, hEnough⟩)


theorem axial_pair_gap_above {θ v : ℝ} {h : ℕ}
    (hθ : 0 < θ) (hTop : 2*(h:ℝ)*θ ≤ Real.pi)
    (hv : oldAxialSq θ h < v) : v ∉ (Finset.Icc 1 h).image (oldAxialSq θ) := by
  intro he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  have hMon := (oldAxialSq_strictMonoOn θ h hθ hTop).monotoneOn
  have hj₀ : j ∈ (↑(Finset.Icc 0 h) : Set ℕ) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2⟩
  have hh₀ : h ∈ (↑(Finset.Icc 0 h) : Set ℕ) :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩
  exact (not_lt_of_ge (hMon hj₀ hh₀ (Finset.mem_Icc.mp hj).2)) hv

theorem normalized_regular_axial_small_candidates (S : Finset ℂ) (h : ℕ)
    (r : ℝ) (h₂ : 2 ≤ h) (h₄ : h ≤ 4) (hm : S.card = 2*h+1)
    (hr : 1 < r)
    (hUpper : r < Real.cos (Real.pi / (S.card : ℝ)) / Real.cos (2*(Real.pi / (S.card : ℝ)))) :
    ∃ J : Finset ℕ, J ⊆ Finset.range h ∧ h ≤ 2*J.card ∧
      ∀ j ∈ J, pairedAxialSq (Real.pi / (S.card : ℝ)) r j ∉
        (Finset.Icc 1 h).image (oldAxialSq (Real.pi / (S.card : ℝ))) := by
  let θ := Real.pi / (S.card : ℝ)
  have hθ : 0 < θ := div_pos Real.pi_pos (by exact_mod_cast (show 0 < S.card by omega))
  have hM : (S.card : ℝ)*θ = Real.pi := by
    dsimp [θ]
    rw [mul_div_cancel₀]
    exact_mod_cast (show S.card ≠ 0 by omega)
  have hT : 2*(h:ℝ)*θ ≤ Real.pi := by
    rw [← hM]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*h ≤ S.card by omega)) hθ.le
  change ∃ J : Finset ℕ, J ⊆ Finset.range h ∧ h ≤ 2*J.card ∧
    ∀ j ∈ J, pairedAxialSq θ r j ∉ (Finset.Icc 1 h).image (oldAxialSq θ)
  have hZero : oldAxialSq θ 0 = 0 := by simp [oldAxialSq]
  have hOne : oldAxialSq θ 1 = FishburnAxialScalar.chordSq (2*θ) := by
    norm_num [oldAxialSq,FishburnAxialScalar.chordSq]
  have hTwo : oldAxialSq θ 2 = FishburnAxialScalar.chordSq (4*θ) := by
    norm_num [oldAxialSq,FishburnAxialScalar.chordSq]
  have hL0 : pairedAxialSq θ r 0 = FishburnAxialScalar.levelSq θ r := by
    norm_num [pairedAxialSq,FishburnAxialScalar.levelSq]
  have hL1 : pairedAxialSq θ r 1 = FishburnAxialScalar.levelSq (3*θ) r := by
    norm_num [pairedAxialSq,FishburnAxialScalar.levelSq]
  have hFirst (hA : 0 < FishburnAxialScalar.levelSq θ r)
      (hB : FishburnAxialScalar.levelSq θ r < FishburnAxialScalar.chordSq (2*θ)) :
      pairedAxialSq θ r 0 ∉ (Finset.Icc 1 h).image (oldAxialSq θ) := by
    rw [← hL0, ← hZero] at hA
    rw [← hL0, ← hOne] at hB
    exact axial_squared_gap_not_mem hθ hT (by omega) hA hB
  have hSecond (hA : FishburnAxialScalar.chordSq (2*θ) < FishburnAxialScalar.levelSq (3*θ) r)
      (hB : FishburnAxialScalar.levelSq (3*θ) r < FishburnAxialScalar.chordSq (4*θ)) :
      pairedAxialSq θ r 1 ∉ (Finset.Icc 1 h).image (oldAxialSq θ) := by
    rw [← hL1, ← hOne] at hA
    rw [← hL1, ← hTwo] at hB
    exact axial_squared_gap_not_mem hθ hT (by omega) hA hB
  by_cases h5 : h = 2
  · have hm5 : S.card = 5 := by omega
    have he : θ = Real.pi / 5 := by simp [θ,hm5]
    have hp := FishburnAxialScalar.pentagon_one_level_new r hr.le
    change (0 < FishburnAxialScalar.levelSq (Real.pi/5) r ∧ _ ) ∨ _ at hp
    rw [← he] at hp
    rcases hp with ⟨ha,hb⟩ | ha
    · refine ⟨{0}, ?_, by simp [h5], ?_⟩
      · intro j hj
        have hj' := Finset.mem_singleton.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
        exact hFirst ha hb
    · refine ⟨{1}, ?_, by simp [h5], ?_⟩
      · intro j hj
        have hj' := Finset.mem_singleton.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
        apply axial_pair_gap_above hθ hT
        rwa [h5,hTwo,hL1]
  · have h73 :
        (0 < FishburnAxialScalar.levelSq θ r ∧
          FishburnAxialScalar.levelSq θ r < FishburnAxialScalar.chordSq (2*θ)) ∧
        (FishburnAxialScalar.chordSq (2*θ) < FishburnAxialScalar.levelSq (3*θ) r ∧
          FishburnAxialScalar.levelSq (3*θ) r < FishburnAxialScalar.chordSq (4*θ)) := by
      change r < Real.cos θ / Real.cos (2*θ) at hUpper
      by_cases h7 : h = 3
      · have hm7 : S.card = 7 := by omega
        have he : θ = Real.pi/7 := by simp [θ,hm7]
        rw [he] at hUpper ⊢
        exact FishburnAxialScalar.heptagon_two_levels_new r hr.le hUpper
      · have hm9 : S.card = 9 := by omega
        have he : θ = Real.pi/9 := by simp [θ,hm9]
        rw [he] at hUpper ⊢
        exact FishburnAxialScalar.nonagon_two_levels_new r hr.le hUpper
    let J : Finset ℕ := {0,1}
    have hJ : J ⊆ Finset.range h := by
      intro j hj
      simp [J] at hj
      exact Finset.mem_range.mpr (by omega)
    refine ⟨J, hJ, ?_, ?_⟩
    · have hC : J.card = 2 := by decide
      rw [hC]; omega
    · intro j hj
      simp [J] at hj
      rcases hj with rfl | rfl
      · exact hFirst h73.1.1 h73.1.2
      · exact hSecond h73.2.1 h73.2.2

theorem normalized_regular_axial_strict (S : Finset ℂ) (h : ℕ)
    (r : ℝ) (h₂ : 2 ≤ h) (hm : S.card = 2*h+1) (hReg : regularRootPolygon S)
    (hr : 0 < r) (hx : (r : ℂ) ∉ S) (hAx : stable S (reflect (r : ℂ)))
    (hS : ∀ z ∈ S, Complex.normSq z = 1)
    (hE : allExtreme (insert (r : ℂ) S)) :
    (S.card + 1).choose 2 < ∑ p ∈ insert (r : ℂ) S, pinnedCount (insert (r : ℂ) S) p := by
  by_cases hLg : 5 ≤ h
  · exact normalized_regular_axial_large_strict S h r hLg hm hReg hr hx hAx hS hE
  by_cases hI : r ≤ 1
  · exact normalized_regular_axial_interior_strict S h r h₂ hm hReg hr hx hAx hS hE hI
  have hr₁ : 1 < r := by linarith
  have hh := axial_midpoint_convex_range S r h h₂ hm hr hReg hx hAx hS hE
  obtain ⟨J,hJ,hEnough,hNew⟩ :=
    normalized_regular_axial_small_candidates S h r h₂ (by omega) hm hr₁ hh.2.2
  exact normalized_regular_axial_strict_of_candidates S h r J hm hReg hr hx hAx hS hh.1
    hJ hNew (Or.inr ⟨hr₁,hEnough⟩)


open scoped ComplexConjugate

def planarSimilarity (a o : ℂ) : ℂ →ᵃ[ℝ] ℂ where
  toFun z := a * (z-o)
  linear :=
    { toFun := fun z => a*z
      map_add' := mul_add a
      map_smul' := fun r z => by change a * ((r : ℂ)*z) = (r : ℂ)*(a*z); ring }
  map_vadd' p v := by
    change a*(v+p-o) = a*v+a*(p-o)
    ring

theorem planarSimilarity_inj {a o : ℂ} (ha : a ≠ 0) :
    Function.Injective (planarSimilarity a o) := by
  intro x y h
  change a*(x-o) = a*(y-o) at h
  have he := mul_left_cancel₀ ha h
  linear_combination he

theorem planarSimilarity_dist (a o x y : ℂ) :
    dist (planarSimilarity a o x) (planarSimilarity a o y) = ‖a‖ * dist x y := by
  simp only [dist_eq_norm]
  change ‖a*(x-o)-a*(y-o)‖ = ‖a‖ * ‖x-y‖
  rw [show a*(x-o)-a*(y-o)=a*(x-y) by ring, norm_mul]

theorem planarSimilarity_extreme (V : Finset ℂ) (a o : ℂ) (ha : a ≠ 0) (hE : allExtreme V) :
    allExtreme (V.image (planarSimilarity a o)) := by
  let F := planarSimilarity a o
  have hInj : Function.Injective F := planarSimilarity_inj ha
  intro w hw
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  rw [← Finset.image_erase hInj]
  change F z ∉ convexHull ℝ ((↑((V.erase z).image F)) : Set ℂ)
  rw [Finset.coe_image, ← F.image_convexHull]
  rintro ⟨v,hv,hEq⟩
  exact hE z hz ((hInj hEq) ▸ hv)

theorem planarSimilarity_pinned (V : Finset ℂ) (a o p : ℂ) (ha : a ≠ 0) :
    pinnedCount (V.image (planarSimilarity a o)) (planarSimilarity a o p) =
    pinnedCount V p := by
  let F := planarSimilarity a o
  have hInj : Function.Injective F := planarSimilarity_inj ha
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [pinnedCount,pinnedCount,← Finset.image_erase hInj,Finset.image_image]
  have hF : (fun z => dist (F z) (F p)) =
      (fun d : ℝ => ‖a‖*d) ∘ (fun z => dist z p) := funext fun z => planarSimilarity_dist a o z p
  change ((V.erase p).image (fun z => dist (F z) (F p))).card = _
  rw [hF, ← Finset.image_image]
  exact Finset.card_image_of_injOn (fun _ _ _ _ he => mul_left_cancel₀ ha' he)

theorem planarSimilarity_sum (V : Finset ℂ) (a o : ℂ) (ha : a ≠ 0) :
    (∑ p ∈ V.image (planarSimilarity a o), pinnedCount (V.image (planarSimilarity a o)) p) =
      ∑ p ∈ V, pinnedCount V p := by
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun p _ => planarSimilarity_pinned V a o p ha)
  · exact fun _ _ _ _ h => planarSimilarity_inj ha h

theorem planarSimilarity_regular (S : Finset ℂ) (a o : ℂ) (ha : a ≠ 0)
    (hReg : regularRootPolygon (S.image (fun z => z-o))) :
    regularRootPolygon (S.image (planarSimilarity a o)) := by
  let F := planarSimilarity a o
  have hInj : Function.Injective F := planarSimilarity_inj ha
  have hT : Function.Injective (fun z : ℂ => z-o) := fun _ _ h => by linear_combination h
  have hC₁ : (S.image F).card = S.card := Finset.card_image_of_injOn hInj.injOn
  have hC₂ : (S.image (fun z => z-o)).card = S.card := Finset.card_image_of_injOn hT.injOn
  obtain ⟨p,hp,hRoot⟩ := hReg
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  refine ⟨F v, Finset.mem_image_of_mem _ hv, ?_⟩
  intro z
  have hz : F (z/a+o) = z := by
    change a*(z/a+o-o)=z
    rw [add_sub_cancel_right, mul_comm, div_mul_cancel₀ _ ha]
  have hpow : z^S.card = a^S.card * ((z/a+o)-o)^S.card := by
    conv_lhs => rw [← hz]
    change (a*((z/a+o)-o))^S.card = _
    exact mul_pow ..
  rw [hC₁,hpow]
  change z ∈ S.image F ↔ a^S.card*((z/a+o)-o)^S.card = (a*(v-o))^S.card
  rw [mul_pow]
  constructor
  · intro h
    obtain ⟨w,hw,hEq⟩ := Finset.mem_image.mp h
    have he : w = z/a+o := hInj (hEq.trans hz.symm)
    subst w
    have hM : (z/a+o)-o ∈ S.image (fun w => w-o) := Finset.mem_image_of_mem _ hw
    have hR := (hRoot _).mp hM
    rw [hC₂] at hR
    rw [hR]
  · intro h
    have hR := mul_left_cancel₀ (pow_ne_zero _ ha) h
    have hM : (z/a+o)-o ∈ S.image (fun w => w-o) := (hRoot _).mpr (by rwa [hC₂])
    obtain ⟨w,hw,hW⟩ := Finset.mem_image.mp hM
    have he : w = z/a+o := hT hW
    subst w
    exact Finset.mem_image.mpr ⟨_,hw,hz⟩

theorem regular_odd_offcenter_relative
    (S : Finset ℂ) (x o : ℂ) (R : ℝ) (h : ℕ)
    (hm : S.card = 2*h+1) (h₁ : 1 ≤ h) (hR : 0 < R) (hxo : x ≠ o) (hx : x ∉ S)
    (hReg : regularRootPolygon (S.image (fun z => z-o)))
    (hS : ∀ z ∈ S, Complex.normSq (z-o) = R^2)
    (hE : allExtreme (insert x S)) :
    (S.card+1).choose 2 ≤ (∑ p ∈ insert x S, pinnedCount (insert x S) p) ∧
      (2 ≤ h → (S.card+1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p) := by
  let y := x-o
  let a := conj y / (((R * ‖y‖) : ℝ) : ℂ)
  let F := planarSimilarity a o
  let r := ‖y‖/R
  let T := S.image F
  have hy : y ≠ 0 := sub_ne_zero.mpr hxo
  have hNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hDen : 0 < R * ‖y‖ := mul_pos hR hNorm
  have ha : a ≠ 0 := by
    dsimp [a]
    exact div_ne_zero (fun e => hy (by simpa using congrArg (starRingEnd ℂ) e))
      (by exact_mod_cast hDen.ne')
  have hInj : Function.Injective F := planarSimilarity_inj ha
  have hr : 0 < r := div_pos hNorm hR
  have hxF : F x = (r : ℂ) := by
    change (conj y / (((R*‖y‖):ℝ):ℂ))*y = ((‖y‖/R:ℝ):ℂ)
    rw [div_mul_eq_mul_div₀, mul_comm (conj y), Complex.mul_conj, ← Complex.sq_norm]
    push_cast
    field_simp [hR.ne',hNorm.ne']
    ring
  have hTReg : regularRootPolygon T := planarSimilarity_regular S a o ha hReg
  have hTx : (r : ℂ) ∉ T := by
    rw [← hxF]
    rintro he
    obtain ⟨z,hz,hzx⟩ := Finset.mem_image.mp he
    exact hx ((hInj hzx) ▸ hz)
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hInj.injOn
  have hTnorm : ∀ z ∈ T, Complex.normSq z = 1 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    change Complex.normSq (a*(w-o)) = 1
    rw [Complex.normSq_mul, hS w hw]
    dsimp [a]
    rw [Complex.normSq_div, Complex.normSq_conj, ← Complex.sq_norm, Complex.normSq_ofReal]
    field_simp
    ring
  have hTE : allExtreme (insert (r : ℂ) T) := by
    have hp := planarSimilarity_extreme (insert x S) a o ha hE
    rw [Finset.image_insert,hxF] at hp
    exact hp
  have hSum := planarSimilarity_sum (insert x S) a o ha
  rw [Finset.image_insert,hxF] at hSum
  change (∑ p ∈ insert (r : ℂ) T, pinnedCount (insert (r : ℂ) T) p) = _ at hSum
  have hTm := hTcard.trans hm
  have hN : ∀ z ∈ T, Complex.normSq z = (1:ℝ)^2 := by simpa using hTnorm
  by_cases hAx : stable T (reflect (r : ℂ))
  · have hStrict (hh : 2 ≤ h) :=
      normalized_regular_axial_strict T h r hh hTm hTReg hr hTx hAx hTnorm hTE
    have hLe : (T.card+1).choose 2 ≤
        ∑ p ∈ insert (r : ℂ) T, pinnedCount (insert (r : ℂ) T) p := by
      by_cases hh : 2 ≤ h
      · exact (hStrict hh).le
      · exact regular_axial_three T (r : ℂ) 1 hTReg (by norm_num) (by omega) hTx
          (by exact_mod_cast hr.ne') hAx hN
    rw [hTcard,hSum] at hLe
    refine ⟨hLe, fun hh => ?_⟩
    have hh' := hStrict hh
    rwa [hTcard,hSum] at hh'
  · have hStrict := odd_offcenter_regular_offaxis_strict T (r : ℂ) 1 h hTReg (by norm_num)
      hTm hTx (by exact_mod_cast hr.ne') hAx hN
    rw [hTcard,hSum] at hStrict
    exact ⟨hStrict.le, fun _ => hStrict⟩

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

theorem relative_nonregular_odd_offcenter_strict
    (S : Finset ℂ) (x o : ℂ) (R : ℝ) (h : ℕ)
    (hm : S.card = 2*h+1) (hR : 0 < R) (hxo : x ≠ o) (hx : x ∉ S)
    (hS : ∀ z ∈ S, Complex.normSq (z-o) = R^2)
    (hNo : ¬ regularRootPolygon (S.image (fun z => z-o))) :
    (S.card+1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p := by
  let F := planarSimilarity 1 o
  let T := S.image F
  have hF (z : ℂ) : F z = z-o := by change 1*(z-o) = z-o; rw [one_mul]
  have hT : T = S.image (fun z => z-o) := congrArg (fun f : ℂ → ℂ => S.image f) (funext hF)
  have hInj : Function.Injective F := planarSimilarity_inj one_ne_zero
  have hCard : T.card = S.card := Finset.card_image_of_injOn hInj.injOn
  have hXt : F x ∉ T := by
    intro he
    obtain ⟨z,hz,hE⟩ := Finset.mem_image.mp he
    exact hx ((hInj hE) ▸ hz)
  have hX₀ : F x ≠ 0 := by rw [hF]; exact sub_ne_zero.mpr hxo
  have hST : ∀ z ∈ T, Complex.normSq z = R^2 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    rw [hF]
    exact hS w hw
  have hStrict := odd_offcenter_of_nonregular_root_polygon T (F x) R h hR
    (hCard.trans hm) hXt hX₀ hST (by rwa [hT])
  have hSum := planarSimilarity_sum (insert x S) 1 o one_ne_zero
  rw [Finset.image_insert] at hSum
  rwa [hCard,hSum] at hStrict

theorem fishburn_one_circular_exception (S : Finset ℂ) (x o : ℂ) (R : ℝ)
    (hSize : 2 ≤ S.card) (hR : 0 < R) (hx : x ∉ S)
    (hS : ∀ z ∈ S, Complex.normSq (z-o) = R^2) (hE : allExtreme (insert x S)) :
    ((S.card+1).choose 2 ≤ ∑ p ∈ insert x S, pinnedCount (insert x S) p) ∧
    (x ≠ o → S.card % 2 = 1 → 5 ≤ S.card →
      (S.card+1).choose 2 < ∑ p ∈ insert x S, pinnedCount (insert x S) p) := by
  by_cases hxo : x = o
  · subst x
    have ho := hE o (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hx] at ho
    exact ⟨centered_exception_outside_convexHull S o R hR hSize hS ho,
      fun h _ _ => (h rfl).elim⟩
  · by_cases hOdd : S.card % 2 = 1
    · let h := S.card/2
      have hm : S.card = 2*h+1 := by dsimp [h]; omega
      by_cases hReg : regularRootPolygon (S.image (fun z => z-o))
      · have hh := regular_odd_offcenter_relative S x o R h hm (by omega)
          hR hxo hx hReg hS hE
        exact ⟨hh.1, fun _ _ h₅ => hh.2 (by omega)⟩
      · have hh := relative_nonregular_odd_offcenter_strict S x o R h hm hR hxo hx hS hReg
        exact ⟨hh.le, fun _ _ _ => hh⟩
    · let h := S.card/2
      have hm : S.card = 2*h := by dsimp [h]; omega
      exact ⟨one_circular_exception_even S x o R h hm hR hx hxo hS, fun _ h _ => (hOdd h).elim⟩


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
#print axioms FishburnCircular.newPins_stable_reflect
#print axioms FishburnCircular.newPins_axial_fiber
#print axioms FishburnCircular.newPins_axial_card
#print axioms FishburnCircular.regular_axial_unique_fixed
#print axioms FishburnCircular.regular_axial_new_levels_count
#print axioms FishburnCircular.vertex_ray_contradicts_extreme
#print axioms FishburnCircular.axial_adjacent_corner_cutoff
#print axioms FishburnCircular.axial_midpoint_root_class
#print axioms FishburnCircular.axial_midpoint_odd_rays
#print axioms FishburnCircular.axial_midpoint_convex_range
#print axioms FishburnCircular.axialRay_dist_sq
#print axioms FishburnCircular.axialRay_to_real_dist_sq
#print axioms FishburnCircular.axial_exact_squared_old_levels
#print axioms FishburnCircular.axial_squared_gap_not_mem
#print axioms FishburnCircular.axial_paired_points_actual_counts
#print axioms FishburnCircular.normalized_regular_axial_strict_of_candidates
#print axioms FishburnCircular.axial_pair_gap_of_interior
#print axioms FishburnCircular.normalized_regular_axial_interior_strict
#print axioms FishburnCircular.axial_pair_gap_of_outer_large
#print axioms FishburnCircular.normalized_regular_axial_large_strict
#print axioms FishburnCircular.axial_pair_gap_above
#print axioms FishburnCircular.normalized_regular_axial_small_candidates
#print axioms FishburnCircular.normalized_regular_axial_strict
#print axioms FishburnCircular.planarSimilarity_extreme
#print axioms FishburnCircular.planarSimilarity_pinned
#print axioms FishburnCircular.planarSimilarity_sum
#print axioms FishburnCircular.planarSimilarity_regular
#print axioms FishburnCircular.regular_odd_offcenter_relative
#print axioms FishburnCircular.centered_exception_outside_convexHull
#print axioms FishburnCircular.relative_nonregular_odd_offcenter_strict
#print axioms FishburnCircular.fishburn_one_circular_exception
