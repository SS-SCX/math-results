import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Projected triangle: third-moment polynomial comparison

This file certifies the real-algebraic comparison after the two projected
probability moments have been evaluated. It does not formalize the geometric
projection, evaluation of those integrals, or directional averaging.
-/

namespace TriangleThirdMoment

noncomputable section

/-- Third absolute difference moment from two draws of the normalized
projected boundary distribution, as a polynomial in its mixture weight. -/
def boundaryMoment (x a : ℝ) : ℝ :=
  a ^ 2 * x ^ 3 / 10 + (1 - a) ^ 2 * (1 - x) ^ 3 / 10
    + a * (1 - a) * (1 - x * (1 - x)) / 2

/-- Third absolute difference moment from two draws of the normalized
projected uniform area distribution, as a polynomial in the middle knot. -/
def interiorMoment (x : ℝ) : ℝ :=
  2 / 35 - 3 * x * (1 - x) / 35 + 2 * (x * (1 - x)) ^ 2 / 105

theorem boundary_reflect (x a : ℝ) :
    boundaryMoment (1 - x) (1 - a) = boundaryMoment x a := by
  unfold boundaryMoment
  ring

theorem interior_reflect (x : ℝ) :
    interiorMoment (1 - x) = interiorMoment x := by
  unfold interiorMoment
  ring

theorem lower_endpoint_expansion (x : ℝ) :
    840 * (boundaryMoment x (x / 2) - interiorMoment x) =
      9 + 27 * (1 - x) ^ 2 + x ^ 2 * (95 - 52 * x) + 26 * x ^ 4 := by
  unfold boundaryMoment interiorMoment
  ring

theorem lower_endpoint_gap {x : ℝ} (hx : x ≤ 1) :
    9 / 840 ≤ boundaryMoment x (x / 2) - interiorMoment x := by
  have hsource := lower_endpoint_expansion x
  have hnonneg : 0 ≤ x ^ 2 * (95 - 52 * x) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [sq_nonneg (1 - x), pow_nonneg (sq_nonneg x) 2]

theorem upper_endpoint_gap {x : ℝ} (hx : 0 ≤ x) :
    9 / 840 ≤ boundaryMoment x ((1 + x) / 2) - interiorMoment x := by
  have h := lower_endpoint_gap (x := 1 - x) (by linarith)
  have ha : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
  rw [← ha, boundary_reflect, interior_reflect] at h
  exact h

theorem interpolation_identity (x a : ℝ) :
    boundaryMoment x a =
      (1 - (2 * a - x)) * boundaryMoment x (x / 2)
        + (2 * a - x) * boundaryMoment x ((1 + x) / 2)
        + ((2 - x * (1 - x)) / 5) * (a - x / 2) * ((1 + x) / 2 - a) := by
  unfold boundaryMoment
  ring

/-- Certified polynomial comparison with a uniform, strictly positive gap.
The hypotheses are the normalized triangle knot range and the geometric
interval for the boundary mixture weight. -/
theorem projected_polynomial_gap {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha0 : x / 2 ≤ a) (ha1 : a ≤ (1 + x) / 2) :
    9 / 840 ≤ boundaryMoment x a - interiorMoment x := by
  have hl := lower_endpoint_gap hx1
  have hu := upper_endpoint_gap hx0
  have ht0 : 0 ≤ 2 * a - x := by linarith
  have ht1 : 0 ≤ 1 - (2 * a - x) := by linarith
  have hc : 0 ≤ (2 - x * (1 - x)) / 5 := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hcorrection : 0 ≤ ((2 - x * (1 - x)) / 5) *
      (a - x / 2) * ((1 + x) / 2 - a) :=
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr ha0)) (sub_nonneg.mpr ha1)
  have hleft := mul_le_mul_of_nonneg_left hl ht1
  have hright := mul_le_mul_of_nonneg_left hu ht0
  rw [interpolation_identity]
  linarith

theorem projected_polynomial_strict {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha0 : x / 2 ≤ a) (ha1 : a ≤ (1 + x) / 2) :
    interiorMoment x < boundaryMoment x a := by
  linarith [projected_polynomial_gap hx0 hx1 ha0 ha1]

end

end TriangleThirdMoment

#print axioms TriangleThirdMoment.projected_polynomial_gap
#print axioms TriangleThirdMoment.projected_polynomial_strict
