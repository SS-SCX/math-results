import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial

namespace QNarayana

noncomputable def qInt (r : ℕ) : ℤ[X] := ∑ i ∈ Finset.range r, X ^ i

noncomputable def qBlock (r t : ℕ) : ℤ[X] := ∑ i ∈ Finset.range t, X ^ (r * i)

@[simp] theorem qInt_zero : qInt 0 = 0 := by simp [qInt]
@[simp] theorem qInt_succ (r : ℕ) : qInt (r + 1) = qInt r + X ^ r := by
  simp [qInt, Finset.sum_range_succ]

theorem qInt_add (a b : ℕ) : qInt (a + b) = qInt a + X ^ a * qInt b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, qInt_succ, qInt_succ, ih, pow_add, mul_add, add_assoc]

theorem one_sub_X_mul_qInt (r : ℕ) : (1 - X) * qInt r = 1 - X ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [qInt_succ, mul_add, ih, pow_succ]
    ring

theorem coeff_qInt (r k : ℕ) :
    (qInt r).coeff k = if k < r then 1 else 0 := by
  simp [qInt, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, Finset.mem_range]

theorem natDegree_qInt (r : ℕ) (hr : 0 < r) : (qInt r).natDegree = r - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_qInt, if_neg (by omega)]
  · rw [coeff_qInt, if_pos (by omega : r - 1 < r)]
    norm_num

theorem reverse_qInt (r : ℕ) (hr : 0 < r) : (qInt r).reverse = qInt r := by
  ext k
  rw [Polynomial.coeff_reverse, natDegree_qInt r hr]
  by_cases h : k ≤ r - 1
  · rw [Polynomial.revAt_le h, coeff_qInt, coeff_qInt,
      if_pos (by omega : r - 1 - k < r), if_pos (by omega : k < r)]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : r - 1 < k)]

theorem qInt_ne_zero (r : ℕ) (hr : 0 < r) : qInt r ≠ 0 := by
  intro h
  have hh := congrArg (fun P : ℤ[X] => P.coeff 0) h
  simp [coeff_qInt, hr] at hh

theorem quotient_coeff_difference (r k : ℕ) {F Q : ℤ[X]} (hF : F = qInt r * Q) :
    Q.coeff k = ((1 - X) * F).coeff k + (if r ≤ k then Q.coeff (k - r) else 0) := by
  have h : ((1 - X) * F) = Q - X ^ r * Q := by
    rw [hF, ← mul_assoc, one_sub_X_mul_qInt, sub_mul, one_mul]
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  omega

theorem quotient_reverse (r : ℕ) (hr : 0 < r) {F Q : ℤ[X]}
    (hF : F = qInt r * Q) (hPal : F.reverse = F) : Q.reverse = Q := by
  have h := hPal
  rw [hF, Polynomial.reverse_mul_of_domain, reverse_qInt r hr] at h
  exact mul_left_cancel₀ (qInt_ne_zero r hr) h

theorem quotient_coeff_nonnegative_of_middle (r : ℕ) (hr : 0 < r) {F Q : ℤ[X]}
    (hF : F = qInt r * Q) (hPal : F.reverse = F)
    (hInc : ∀ k, 2 * k ≤ F.natDegree → 0 ≤ ((1 - X) * F).coeff k) :
    ∀ k, 0 ≤ Q.coeff k := by
  by_cases hQ₀ : Q = 0
  · simp [hQ₀]
  have hDeg : Q.natDegree ≤ F.natDegree := by
    rw [hF, Polynomial.natDegree_mul (qInt_ne_zero r hr) hQ₀]
    omega
  have hLow (k : ℕ) (hk : 2 * k ≤ Q.natDegree) : 0 ≤ Q.coeff k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hC := hInc k (hk.trans hDeg)
      rw [quotient_coeff_difference r k hF]
      split_ifs with h
      · exact add_nonneg hC (ih (k - r) (by omega) (by omega))
      · simpa using hC
  intro k
  by_cases hk : k ≤ Q.natDegree
  · by_cases hk' : 2 * k ≤ Q.natDegree
    · exact hLow k hk'
    · have hs := congrArg (fun P : ℤ[X] => P.coeff k) (quotient_reverse r hr hF hPal)
      change Q.reverse.coeff k = Q.coeff k at hs
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le hk] at hs
      rw [← hs]
      exact hLow _ (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem quotient_coeff_nonnegative_of_unimodal (r : ℕ) (hr : 0 < r) {F Q : ℤ[X]}
    (hF : F = qInt r * Q) (hPal : F.reverse = F) (hInit : 0 ≤ F.coeff 0)
    (hInc : ∀ k, 2 * (k + 1) ≤ F.natDegree → F.coeff k ≤ F.coeff (k + 1)) :
    ∀ k, 0 ≤ Q.coeff k := by
  apply quotient_coeff_nonnegative_of_middle r hr hF hPal
  intro k hk
  have h : ((1 - X) * F).coeff k = F.coeff k - (X * F).coeff k := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub]
  rw [h, ← pow_one (X : ℤ[X]), Polynomial.coeff_X_pow_mul']
  cases k with
  | zero => simpa using hInit
  | succ k =>
    simp only [Nat.le_add_left 1 k, ↓reduceIte, Nat.add_sub_cancel]
    exact sub_nonneg.mpr (hInc k hk)

theorem qInt_mul_block (r t : ℕ) : qInt (r * t) = qInt r * qBlock r t := by
  induction t with
  | zero => simp [qBlock]
  | succ t ih =>
    rw [Nat.mul_succ, qInt_add, ih]
    simp only [qBlock, Finset.sum_range_succ, mul_add]
    ring

theorem mod_three_factor (m t : ℕ) (h : m + 2 = 3 * t) :
    qInt (m + 3) + X + X ^ 2 = qInt 3 * (1 + X * qBlock 3 t) := by
  have hh : m + 3 = 1 + (m + 2) := by omega
  rw [hh, qInt_add, h, qInt_mul_block, qInt_succ, qInt_zero]
  simp only [zero_add, pow_zero, pow_one]
  have h3 : qInt 3 = 1 + X + X ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, qInt_succ]
    rw [show (2 : ℕ) = 1 + 1 by decide, qInt_succ, qInt_succ, qInt_zero]
    simp
  rw [h3]
  ring

end QNarayana

#print axioms QNarayana.qInt_add
#print axioms QNarayana.one_sub_X_mul_qInt
#print axioms QNarayana.coeff_qInt
#print axioms QNarayana.natDegree_qInt
#print axioms QNarayana.reverse_qInt
#print axioms QNarayana.quotient_coeff_difference
#print axioms QNarayana.quotient_reverse
#print axioms QNarayana.quotient_coeff_nonnegative_of_unimodal
#print axioms QNarayana.qInt_mul_block
#print axioms QNarayana.mod_three_factor
