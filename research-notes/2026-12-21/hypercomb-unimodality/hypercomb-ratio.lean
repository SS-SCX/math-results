import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace GalvinSharpeTerminal

noncomputable section

def endpointRatio (n b : ℕ) : ℝ :=
  ((n : ℝ) + 1) / ((b : ℝ) + 1) + (n : ℝ) / (b : ℝ) +
    2 / ((b : ℝ) * ((b : ℝ) + 1))

def defect (n b : ℕ) : ℝ :=
  (b : ℝ) * ((b : ℝ) - 2 * (n : ℝ)) - (n : ℝ) - 2

def recurrenceFactor (n b j : ℕ) : ℝ :=
  endpointRatio n b + 2 * ((j : ℝ) - 1) / (b : ℝ)^2

theorem endpoint_gap_identity (n b : ℕ) (hb : 0 < b) :
    1 - endpointRatio n b = defect n b / ((b : ℝ) * ((b : ℝ) + 1)) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
  unfold endpointRatio defect
  field_simp [hb0.ne', hb1]; ring

theorem defect_at_threshold (n b : ℕ) (he : b = 2 * n + 1) :
    defect n b = (n : ℝ) - 1 := by
  have he' : (b : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast he
  unfold defect
  rw [he']
  ring

theorem defect_nonneg_iff (n b : ℕ) (hn : 0 < n) :
    0 ≤ defect n b ↔ 2 * n + 1 ≤ b := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by positivity
  constructor
  · intro hd
    by_contra hh
    have hhN : b ≤ 2 * n := by omega
    have hhR : (b : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hhN
    have hp : (b : ℝ) * ((b : ℝ) - 2 * (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb' (sub_nonpos.mpr hhR)
    unfold defect at hd
    linarith
  · intro hh
    have hhR : 2 * (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hh
    have hp : (b : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 2 * (n : ℝ)) := by
      calc
        (b : ℝ) = (b : ℝ) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb'
    unfold defect
    linarith

theorem defect_eq_zero_iff (n b : ℕ) (hn : 0 < n) :
    defect n b = 0 ↔ n = 1 ∧ b = 3 := by
  constructor
  · intro h
    have hb := (defect_nonneg_iff n b hn).mp h.ge
    by_cases he : b = 2*n+1
    · rw [defect_at_threshold n b he] at h
      have hnreal : (n : ℝ) = 1 := sub_eq_zero.mp h
      have hnN : n = 1 := by exact_mod_cast hnreal
      exact ⟨hnN, by omega⟩
    · have hab : 2*n+2 ≤ b := by omega
      have hR : 2*(n : ℝ)+2 ≤ (b : ℝ) := by exact_mod_cast hab
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hp : (b : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 2*(n : ℝ)) := by
        calc
          (b : ℝ) = (b : ℝ) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      unfold defect at h
      linarith
  · rintro ⟨rfl, rfl⟩
    norm_num [defect]

theorem endpoint_ratio_le_one_iff (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    endpointRatio n b ≤ 1 ↔ 2*n+1 ≤ b := by
  have hd : 0 < (b : ℝ) * ((b : ℝ)+1) := by positivity
  calc
    endpointRatio n b ≤ 1 ↔ 0 ≤ 1 - endpointRatio n b := sub_nonneg.symm
    _ ↔ 0 ≤ defect n b := by
      rw [endpoint_gap_identity n b hb, le_div_iff₀ hd, zero_mul]
    _ ↔ _ := defect_nonneg_iff n b hn

theorem endpoint_ratio_eq_one_iff (n b : ℕ) (hn : 0 < n) (hb : 0 < b) :
    endpointRatio n b = 1 ↔ n = 1 ∧ b = 3 := by
  have hd : (b : ℝ) * ((b : ℝ)+1) ≠ 0 := by positivity
  calc
    endpointRatio n b = 1 ↔ 1 - endpointRatio n b = 0 := by constructor <;> intro h <;> linarith
    _ ↔ defect n b = 0 := by
      rw [endpoint_gap_identity n b hb]
      simp [div_eq_zero_iff, hd]
    _ ↔ _ := defect_eq_zero_iff n b hn

theorem factor_gap_identity (n b j : ℕ) :
    (j : ℝ) - recurrenceFactor n b j =
      (1 - endpointRatio n b) + ((j : ℝ)-1)*(1 - 2 / (b : ℝ)^2) := by
  unfold recurrenceFactor
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem inverse_square_slack_pos (b : ℕ) (hb : 3 ≤ b) :
    0 < 1 - 2 / (b : ℝ)^2 := by
  have hR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpos : 0 < (b : ℝ)^2 := by positivity
  apply sub_pos.mpr
  rw [div_lt_iff₀ hpos, one_mul]
  have hp : 0 ≤ ((b : ℝ)-3) * ((b : ℝ)+3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem factor_le_cast (n b j : ℕ) (hn : 0 < n) (hb : 2*n+1 ≤ b) (hj : 0 < j) :
    recurrenceFactor n b j ≤ (j : ℝ) := by
  have hmain := (endpoint_ratio_le_one_iff n b hn (by omega)).mpr hb
  have hm : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hnneg := mul_nonneg (sub_nonneg.mpr hm) (inverse_square_slack_pos b (by omega)).le
  apply sub_nonneg.mp
  rw [factor_gap_identity]
  linarith

theorem factor_eq_cast_iff (n b j : ℕ) (hn : 0 < n) (hb : 2*n+1 ≤ b) (hj : 0 < j) :
    recurrenceFactor n b j = (j : ℝ) ↔ n = 1 ∧ b = 3 ∧ j = 1 := by
  have hmain := (endpoint_ratio_le_one_iff n b hn (by omega)).mpr hb
  have hm : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hpos := inverse_square_slack_pos b (by omega)
  have hnneg := mul_nonneg (sub_nonneg.mpr hm) hpos.le
  constructor
  · intro he
    have hs := factor_gap_identity n b j
    rw [he, sub_self] at hs
    have h1 : endpointRatio n b = 1 := by linarith
    have h2 : ((j : ℝ)-1)*(1 - 2 / (b : ℝ)^2) = 0 := by linarith
    have hJ : (j : ℝ) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpos.ne')
    exact ⟨((endpoint_ratio_eq_one_iff n b hn (by omega)).mp h1).1,
      ((endpoint_ratio_eq_one_iff n b hn (by omega)).mp h1).2, by exact_mod_cast hJ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [recurrenceFactor, endpointRatio]

theorem normalized_step (n b j : ℕ) (hn : 0 < n) (hb : 2*n+1 ≤ b) (hj : 0 < j)
    (x y : ℝ) (hy : 0 ≤ y) (hr : (j : ℝ)*x ≤ recurrenceFactor n b j * y) :
    x ≤ y := by
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  exact le_of_mul_le_mul_left (hr.trans (mul_le_mul_of_nonneg_right (factor_le_cast n b j hn hb hj) hy)) hj'

theorem normalized_step_strict (n b j : ℕ) (hn : 0 < n) (hb : 2*n+1 ≤ b) (hj : 0 < j)
    (he : ¬(n = 1 ∧ b = 3 ∧ j = 1))
    (x y : ℝ) (hy : 0 < y) (hr : (j : ℝ)*x ≤ recurrenceFactor n b j * y) :
    x < y := by
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hm : recurrenceFactor n b j < (j : ℝ) :=
    lt_of_le_of_ne (factor_le_cast n b j hn hb hj)
      (fun h => he ((factor_eq_cast_iff n b j hn hb hj).mp h))
  exact lt_of_mul_lt_mul_left (hr.trans_lt (mul_lt_mul_of_pos_right hm hy)) hj'.le

theorem reverse_coefficients_antitone (n b : ℕ) (hn : 0 < n) (hb : 2*n+1 ≤ b)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ j : ℕ, 0 < j → (j : ℝ)*w j ≤ recurrenceFactor n b j * w (j-1)) :
    Antitone w := by
  apply antitone_nat_of_succ_le
  intro i
  have h := normalized_step n b (i+1) hn hb (by omega) (w (i+1)) (w ((i+1)-1))
    (hw _) (hr (i+1) (by omega))
  simpa using h

theorem reverse_coefficients_step_strict (n b j : ℕ) (hn : 0 < n) (hb : 2*n+1 ≤ b)
    (hj : 1 < j) (w : ℕ → ℝ) (hw : 0 < w (j-1))
    (hr : (j : ℝ)*w j ≤ recurrenceFactor n b j * w (j-1)) :
    w j < w (j-1) :=
  normalized_step_strict n b j hn hb (by omega) (by omega) _ _ hw hr

#print axioms endpoint_gap_identity
#print axioms endpoint_ratio_le_one_iff
#print axioms endpoint_ratio_eq_one_iff
#print axioms factor_gap_identity
#print axioms inverse_square_slack_pos
#print axioms factor_le_cast
#print axioms factor_eq_cast_iff
#print axioms normalized_step
#print axioms normalized_step_strict
#print axioms reverse_coefficients_antitone
#print axioms reverse_coefficients_step_strict

end

end GalvinSharpeTerminal
