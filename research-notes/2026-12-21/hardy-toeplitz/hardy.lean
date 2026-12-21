import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace HardyDouglasScalar
noncomputable section

def q (x : ℝ) : ℝ := (18/5)*x-6
def qp (x : ℝ) : ℝ := q x*(q x+6)
def rho (x : ℝ) : ℝ := 1-1/x^2
def lhs (x : ℝ) : ℝ := (q x-1)*(qp x+(q x)^2-q x-2*(q x)^2/rho x)
def rhs₀ (x : ℝ) : ℝ := (q x)^2/rho x
def rhs₁ (x : ℝ) : ℝ := rhs₀ x+x^2-(q x-1)^2

theorem q_sub_one_pos (x : ℝ) (hx : (325/144 : ℝ) ≤ x) : 0 < q x-1 := by
  unfold q
  linarith

theorem denom_pos (x : ℝ) (hx : (325/144 : ℝ) ≤ x) : 0 < x^2-1 := by
  have h : 1 < x := by linarith
  nlinarith [sq_nonneg (x-1)]

theorem rho_as_div (x : ℝ) (hx : x ≠ 0) : rho x = (x^2-1)/x^2 := by
  unfold rho
  field_simp

theorem rho_pos (x : ℝ) (hx : (325/144 : ℝ) ≤ x) : 0 < rho x := by
  have h : 0 < x := by linarith
  rw [rho_as_div x h.ne']
  exact div_pos (denom_pos x hx) (by positivity)

def numerator₀ (x : ℝ) : ℝ :=
  (q x-1)*(5*q x*(x^2-1)-2*(q x)^2)-(q x)^2*x^2

def numerator₁ (x : ℝ) : ℝ :=
  numerator₀ x + (x^2-1)*((q x-1)^2-x^2)

theorem clear_branch₀ (x : ℝ) (hx : (325/144 : ℝ) ≤ x) :
    (x^2-1)*(lhs x-rhs₀ x) = numerator₀ x := by
  have h : x ≠ 0 := ne_of_gt (by linarith)
  have hden := (denom_pos x hx).ne'
  unfold lhs qp rhs₀ numerator₀
  rw [rho_as_div x h]
  field_simp
  ring_nf
  tauto

theorem clear_branch₁ (x : ℝ) (hx : (325/144 : ℝ) ≤ x) :
    (x^2-1)*(lhs x-rhs₁ x) = numerator₁ x := by
  unfold rhs₁ numerator₁
  rw [← clear_branch₀ x hx]
  ring

def shift (x : ℝ) : ℝ := 144*x-325

theorem exact_branch₀_expansion (x : ℝ) :
    (125*144^4 : ℝ)*numerator₀ x =
      847700478000 + 47845404000*shift x + 680088960*(shift x)^2 +
        3309984*(shift x)^3 + 6480*(shift x)^4 := by
  unfold numerator₀ q shift
  ring

theorem exact_branch₁_expansion (x : ℝ) :
    (125*144^4 : ℝ)*numerator₁ x =
      5378764375 + 46875282700*shift x + 839032890*(shift x)^2 +
        4346284*(shift x)^3 + 7975*(shift x)^4 := by
  unfold numerator₁ numerator₀ q shift
  ring

theorem branch₀_strict (x : ℝ) (hx : (325/144 : ℝ) ≤ x) :
    rhs₀ x < lhs x := by
  have ht : 0 ≤ shift x := by unfold shift; linarith
  have hn : 0 < (125*144^4 : ℝ)*numerator₀ x := by
    rw [exact_branch₀_expansion]
    positivity
  have hs : 0 < numerator₀ x := (mul_pos_iff_of_pos_left (by norm_num)).mp hn
  rw [← clear_branch₀ x hx] at hs
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (denom_pos x hx)).mp hs)

theorem branch₁_strict (x : ℝ) (hx : (325/144 : ℝ) ≤ x) :
    rhs₁ x < lhs x := by
  have ht : 0 ≤ shift x := by unfold shift; linarith
  have hn : 0 < (125*144^4 : ℝ)*numerator₁ x := by
    rw [exact_branch₁_expansion]
    positivity
  have hs : 0 < numerator₁ x := (mul_pos_iff_of_pos_left (by norm_num)).mp hn
  rw [← clear_branch₁ x hx] at hs
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (denom_pos x hx)).mp hs)

theorem branch_max_strict (x : ℝ) (hx : (325/144 : ℝ) ≤ x) :
    q x^2/rho x + max 0 (x^2-(q x-1)^2) < lhs x := by
  by_cases h : x^2-(q x-1)^2 ≤ 0
  · rw [max_eq_left h, add_zero]
    exact branch₀_strict x hx
  · rw [max_eq_right (le_of_not_ge h)]
    have h₁ := branch₁_strict x hx
    unfold rhs₁ rhs₀ at h₁
    linarith only [h₁]

#print axioms q_sub_one_pos
#print axioms denom_pos
#print axioms rho_as_div
#print axioms rho_pos
#print axioms clear_branch₀
#print axioms clear_branch₁
#print axioms exact_branch₀_expansion
#print axioms exact_branch₁_expansion
#print axioms branch₀_strict
#print axioms branch₁_strict
#print axioms branch_max_strict

end
end HardyDouglasScalar
