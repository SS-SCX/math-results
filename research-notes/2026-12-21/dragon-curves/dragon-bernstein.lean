import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Polynomial
open scoped BigOperators

namespace DragonCertificate

noncomputable def transform (d : ℕ) (P : Polynomial ℝ) (L U : ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1),
    C (P.coeff i) * (C L + C U * X) ^ i * (1 + X) ^ (d - i)

theorem transform_degree_le (d : ℕ) (P : Polynomial ℝ) (L U : ℝ) :
    (transform d P L U).natDegree ≤ d := by
  have h1 : (C L + C U * X : Polynomial ℝ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have h2 : (1 + X : Polynomial ℝ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  unfold transform
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hh := Finset.mem_range.mp hi
  have h3 := natDegree_pow_le_of_le i h1
  have h4 := natDegree_pow_le_of_le (d - i) h2
  have h5 := natDegree_C_mul_le (P.coeff i) ((C L + C U * X) ^ i)
  have ht := @natDegree_mul_le ℝ _ (C (P.coeff i) * (C L + C U * X) ^ i) ((1 + X) ^ (d - i))
  omega

theorem transform_eval (d : ℕ) (P : Polynomial ℝ) (L U x : ℝ) (hP : P.natDegree ≤ d)
    (hx : 1 + x ≠ 0) :
    (transform d P L U).eval x = (1 + x) ^ d * P.eval ((L + U * x) / (1 + x)) := by
  unfold transform
  rw [eval_finset_sum, eval_eq_sum_range' (p := P) (n := d + 1) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hic := Finset.mem_range.mp hi
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [div_pow, ← show i + (d - i) = d by omega, pow_add]
  have hxp : (1 + x) ^ i ≠ 0 := pow_ne_zero _ hx
  field_simp [hxp]
  ring

noncomputable def homogEval (d : ℕ) (Q : Polynomial ℝ) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), Q.coeff i * a ^ (d - i) * b ^ i

theorem homogEval_div (d : ℕ) (Q : Polynomial ℝ) (a b : ℝ) (hQ : Q.natDegree ≤ d)
    (ha : a ≠ 0) : homogEval d Q a b = a ^ d * Q.eval (b / a) := by
  unfold homogEval
  rw [eval_eq_sum_range' (p := Q) (n := d + 1) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hic := Finset.mem_range.mp hi
  rw [div_pow, ← show i + (d - i) = d by omega, pow_add]
  have hap : a ^ i ≠ 0 := pow_ne_zero _ ha
  field_simp [hap]
  ring

theorem transform_homog_interior (d : ℕ) (P : Polynomial ℝ) (L U t : ℝ) (hP : P.natDegree ≤ d)
    (hLt : L < t) (htU : t < U) :
    homogEval d (transform d P L U) (U - t) (t - L) = (U - L) ^ d * P.eval t := by
  let y := (t - L) / (U - t)
  have hD : U - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt htU)
  have hy : 0 < y := div_pos (sub_pos.mpr hLt) (sub_pos.mpr htU)
  have hy₁ : 0 < 1 + y := by linarith
  have hGap : (U - t) * (1 + y) = U - L := by
    dsimp [y]
    field_simp
  have hRecover : (L + U * y) / (1 + y) = t := by
    apply (div_eq_iff hy₁.ne').2
    dsimp [y]
    field_simp
    ring
  rw [homogEval_div d _ _ _ (transform_degree_le d P L U) hD]
  change (U - t) ^ d * (transform d P L U).eval y = _
  rw [transform_eval d P L U y hP hy₁.ne', hRecover, ← mul_assoc, ← mul_pow, hGap]

theorem transform_homog_closed (d : ℕ) (P : Polynomial ℝ) (L U : ℝ) (hP : P.natDegree ≤ d)
    (hLU : L < U) {t : ℝ} (ht : t ∈ Set.Icc L U) :
    homogEval d (transform d P L U) (U - t) (t - L) = (U - L) ^ d * P.eval t := by
  have hEq : Set.EqOn
      (fun x => homogEval d (transform d P L U) (U - x) (x - L))
      (fun x => (U - L) ^ d * P.eval x) (Set.Ioo L U) :=
    fun x hx => transform_homog_interior d P L U x hP hx.1 hx.2
  have hC₁ : Continuous (fun x => homogEval d (transform d P L U) (U - x) (x - L)) := by
    unfold homogEval
    fun_prop
  have hC₂ : Continuous (fun x => (U - L) ^ d * P.eval x) :=
    continuous_const.mul P.continuous
  have hClos := hEq.closure hC₁ hC₂
  rw [closure_Ioo hLU.ne] at hClos
  exact hClos ht

theorem open_pos_of_transform (d : ℕ) (P : Polynomial ℝ) (L U t : ℝ) (hP : P.natDegree ≤ d)
    (hLt : L < t) (htU : t < U)
    (hn : ∀ i ≤ d, 0 ≤ (transform d P L U).coeff i)
    (hp : ∃ i ≤ d, 0 < (transform d P L U).coeff i) :
    0 < P.eval t := by
  have hPos : 0 < homogEval d (transform d P L U) (U - t) (t - L) := by
    unfold homogEval
    refine Finset.sum_pos' ?_ ?_
    · intro i hi
      have hh := Finset.mem_range.mp hi
      exact mul_nonneg (mul_nonneg (hn i (by omega)) (pow_nonneg (sub_nonneg.mpr htU.le) _))
        (pow_nonneg (sub_nonneg.mpr hLt.le) _)
    · obtain ⟨i, hi, hip⟩ := hp
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      exact mul_pos (mul_pos hip (pow_pos (sub_pos.mpr htU) _))
        (pow_pos (sub_pos.mpr hLt) _)
  rw [transform_homog_interior d P L U t hP hLt htU] at hPos
  exact pos_of_mul_pos_right hPos (pow_nonneg (sub_nonneg.mpr (hLt.le.trans htU.le)) _)

theorem left_endpoint_coeff (d : ℕ) (P : Polynomial ℝ) (L U : ℝ) (hP : P.natDegree ≤ d)
    (hLU : L < U) : (transform d P L U).coeff 0 = P.eval L := by
  have h := transform_homog_closed d P L U hP hLU
    (t := L) (show L ∈ Set.Icc L U from ⟨le_rfl, hLU.le⟩)
  unfold homogEval at h
  rw [sub_self, Finset.sum_eq_single 0] at h
  · simp only [Nat.sub_zero, pow_zero, mul_one] at h
    apply mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hLU.ne'))
    simpa only [mul_comm] using h
  · intro b _ hb
    simp [zero_pow hb]
  · simp

theorem right_endpoint_coeff (d : ℕ) (P : Polynomial ℝ) (L U : ℝ) (hP : P.natDegree ≤ d)
    (hLU : L < U) : (transform d P L U).coeff d = P.eval U := by
  have h := transform_homog_closed d P L U hP hLU
    (t := U) (show U ∈ Set.Icc L U from ⟨hLU.le, le_rfl⟩)
  unfold homogEval at h
  rw [sub_self, Finset.sum_eq_single d] at h
  · simp only [Nat.sub_self, pow_zero, mul_one] at h
    apply mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hLU.ne'))
    simpa only [mul_comm] using h
  · intro b hbr hb
    have hbd := Finset.mem_range.mp hbr
    have hnb : d - b ≠ 0 := by omega
    simp [zero_pow hnb]
  · simp

theorem closed_nonneg_of_transform (d : ℕ) (P : Polynomial ℝ) (L U t : ℝ)
    (hP : P.natDegree ≤ d) (hLU : L < U) (ht : t ∈ Set.Icc L U)
    (hn : ∀ i ≤ d, 0 ≤ (transform d P L U).coeff i) : 0 ≤ P.eval t := by
  have hN : 0 ≤ homogEval d (transform d P L U) (U - t) (t - L) := by
    unfold homogEval
    refine Finset.sum_nonneg fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    exact mul_nonneg (mul_nonneg (hn i (by omega)) (pow_nonneg (sub_nonneg.mpr ht.2) _))
      (pow_nonneg (sub_nonneg.mpr ht.1) _)
  rw [transform_homog_closed d P L U hP hLU ht] at hN
  exact nonneg_of_mul_nonneg_right hN (pow_pos (sub_pos.mpr hLU) _)

theorem closed_pos_of_transform (d : ℕ) (P : Polynomial ℝ) (L U t : ℝ)
    (hP : P.natDegree ≤ d) (hLU : L < U) (ht : t ∈ Set.Icc L U)
    (hn : ∀ i ≤ d, 0 ≤ (transform d P L U).coeff i)
    (hleft : 0 < (transform d P L U).coeff 0)
    (hright : 0 < (transform d P L U).coeff d) : 0 < P.eval t := by
  rcases ht.1.eq_or_lt with h | hLt
  · rw [← h, ← left_endpoint_coeff d P L U hP hLU]; exact hleft
  rcases ht.2.eq_or_lt with h | htU
  · rw [h, ← right_endpoint_coeff d P L U hP hLU]; exact hright
  exact open_pos_of_transform d P L U t hP hLt htU hn ⟨0, Nat.zero_le _, hleft⟩

noncomputable def affineCleared (d : ℕ) (P : Polynomial ℝ) (L U M : ℝ) : Polynomial ℝ :=
  C (M ^ d) * P.comp (C (L / M) + C ((U - L) / M) * X)

theorem affineCleared_degree (d : ℕ) (P : Polynomial ℝ) (L U M : ℝ)
    (hP : P.natDegree ≤ d) : (affineCleared d P L U M).natDegree ≤ d := by
  have h1 : (C (L / M) + C ((U - L) / M) * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  unfold affineCleared
  exact (natDegree_C_mul_le _ _).trans <| natDegree_comp_le.trans <| by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul hP h1)

theorem affine_power_coeff (u v : ℝ) (n k : ℕ) :
    ((C u + C v * X) ^ n).coeff k = u ^ (n - k) * v ^ k * (n.choose k : ℝ) := by
  rw [add_comm (C u), add_pow, Polynomial.finset_sum_coeff]
  have he (j : ℕ) : (C v * X) ^ j * (C u) ^ (n - j) * (n.choose j : Polynomial ℝ) =
      C (u ^ (n - j) * v ^ j * (n.choose j : ℝ)) * X ^ j := by
    simp only [mul_pow, Polynomial.C_pow, Polynomial.C_mul, Polynomial.C_eq_natCast]
    ring
  simp_rw [he, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · intro hk
    have hh : n < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [Nat.choose_eq_zero_of_lt hh]

theorem affineCleared_expanded (d : ℕ) (P : Polynomial ℝ) (L U M : ℝ)
    (hP : P.natDegree ≤ d) (hM : M ≠ 0) :
    affineCleared d P L U M = ∑ i ∈ Finset.range (d + 1),
      C (P.coeff i * M ^ (d - i)) * (C L + C (U - L) * X) ^ i := by
  apply Polynomial.funext
  intro x
  unfold affineCleared
  rw [eval_mul, eval_C, eval_comp, eval_eq_sum_range' (p := P) (n := d + 1) (by omega),
    Finset.mul_sum, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [show L / M + (U - L) / M * x = (L + (U - L) * x) / M by ring,
    div_pow, ← show i + (d - i) = d by omega, pow_add]
  have hmp : M ^ i ≠ 0 := pow_ne_zero _ hM
  field_simp [hmp]
  ring

theorem affineCleared_coeff (d j : ℕ) (P : Polynomial ℝ) (L U M : ℝ)
    (hP : P.natDegree ≤ d) (hM : M ≠ 0) :
    (affineCleared d P L U M).coeff j =
      ∑ i ∈ Finset.range (d + 1),
        P.coeff i * M ^ (d - i) * (i.choose j : ℝ) * L ^ (i - j) * (U - L) ^ j := by
  rw [affineCleared_expanded d P L U M hP hM, finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul, affine_power_coeff]
  ring

theorem transform_affineCleared (d : ℕ) (P : Polynomial ℝ) (L U M : ℝ)
    (hP : P.natDegree ≤ d) (hM : M ≠ 0) :
    transform d (affineCleared d P L U M) 0 1 = C (M ^ d) * transform d P (L / M) (U / M) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono ?_
  intro x hx
  have hx₁ : 1 + x ≠ 0 := ne_of_gt (by linarith [show 0 < x from hx])
  change (transform d (affineCleared d P L U M) 0 1).eval x = _
  rw [transform_eval d _ _ _ _ (affineCleared_degree d P L U M hP) hx₁,
      eval_mul, eval_C, transform_eval d P _ _ _ hP hx₁]
  simp only [zero_add, one_mul, affineCleared, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  have he : L / M + (U - L) / M * (x / (1 + x)) = (L / M + U / M * x) / (1 + x) := by
    field_simp
    ring
  rw [he]
  ring

theorem power_transform_coeff (d j : ℕ) (A : Polynomial ℝ) (hj : j ≤ d) :
    (transform d A 0 1).coeff j =
      ∑ i ∈ Finset.range (j + 1), A.coeff i * ((d - i).choose (j - i) : ℝ) := by
  unfold transform
  rw [Polynomial.finset_sum_coeff]
  simp only [C_0, C_1, one_mul, zero_add, mul_assoc, coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  rw [← Finset.sum_subset (show Finset.range (j + 1) ⊆ Finset.range (d + 1) from
    Finset.range_subset.mpr (by omega))]
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [if_pos (by omega)]
  · intro i _ hi
    have hh : ¬ i ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi
    simp [hh]

theorem choose_fact_reweight (d j i : ℕ) (hj : j ≤ d) (hi : i ≤ j) :
    j.choose i * i.factorial * (d - i).factorial =
      (d - i).choose (j - i) * j.factorial * (d - j).factorial := by
  apply Nat.mul_right_cancel (Nat.factorial_pos (j - i))
  calc
    _ = (j.choose i * i.factorial * (j - i).factorial) * (d - i).factorial := by ring
    _ = j.factorial * (d - i).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hi]
    _ = j.factorial * ((d - i).choose (j - i) * (j - i).factorial * (d - j).factorial) := by
      rw [← show d - i - (j - i) = d - j by omega, Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by ring

noncomputable def codeWeight (d j : ℕ) (A : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    A.coeff i * j.choose i * i.factorial * (d - i).factorial

theorem codeWeight_eq (d j : ℕ) (A : Polynomial ℝ) (hj : j ≤ d) :
    codeWeight d j A = (j.factorial : ℝ) * ((d - j).factorial : ℝ) *
      (transform d A 0 1).coeff j := by
  rw [power_transform_coeff d j A hj, Finset.mul_sum]
  unfold codeWeight
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hh : (j.choose i : ℝ) * i.factorial * (d - i).factorial =
      ((d - i).choose (j - i) : ℝ) * j.factorial * (d - j).factorial := by
    exact_mod_cast choose_fact_reweight d j i hj (by omega)
  rw [show A.coeff i * j.choose i * i.factorial * (d - i).factorial =
    A.coeff i * (j.choose i * i.factorial * (d - i).factorial) by ring, hh]
  ring

theorem code_sign_interval (d : ℕ) (P : Polynomial ℝ) (L U M t : ℝ)
    (hP : P.natDegree ≤ d) (hM : 0 < M) (hLU : L < U)
    (ht : t ∈ Set.Icc (L / M) (U / M))
    (hCert : ∀ j ≤ d, 0 < codeWeight d j (affineCleared d P L U M)) :
    0 < P.eval t := by
  have hPos (j : ℕ) (hj : j ≤ d) : 0 < (transform d P (L / M) (U / M)).coeff j := by
    have h := hCert j hj
    rw [codeWeight_eq d j _ hj, transform_affineCleared d P L U M hP hM.ne',
      coeff_C_mul, ← mul_assoc] at h
    apply pos_of_mul_pos_right h
    positivity
  exact closed_pos_of_transform d P _ _ t hP ((div_lt_div_iff_of_pos_right hM).2 hLU) ht
    (fun i hi => (hPos i hi).le) (hPos 0 (Nat.zero_le _)) (hPos d le_rfl)

noncomputable def center : ℂ := ((1 / 2 : ℝ) : ℂ)
noncomputable def a (h : ℝ) : ℂ := ⟨1 / 2, h⟩
noncomputable def f (h : ℝ) (z : ℂ) : ℂ := a h * z
noncomputable def g (h : ℝ) (z : ℂ) : ℂ := 1 - star (a h) * z

theorem a_norm_lt (h : ℝ) (h₀ : 0 ≤ h) (h₁ : h ≤ 9 / 20) :
    ‖a h‖ < (103 / 153 : ℝ) := by
  have hsq : ‖a h‖ ^ 2 = (1 / 4 : ℝ) + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [a]
    ring
  have hb := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 9 / 20 + h by linarith)
  by_contra! HH
  have hc := mul_nonneg (sub_nonneg.mpr HH)
    (show 0 ≤ ‖a h‖ + (103 / 153 : ℝ) by linarith [norm_nonneg (a h)])
  nlinarith

theorem a_add_star (h : ℝ) : a h + star (a h) = 1 := by
  apply Complex.ext <;> norm_num [a, Complex.add_re, Complex.add_im]

theorem f_center_decomp (h : ℝ) (z : ℂ) :
    f h z - center = a h * (z - center) - star (a h) * center := by
  unfold f
  linear_combination center * (a_add_star h)

theorem g_center_decomp (h : ℝ) (z : ℂ) :
    g h z - center = a h * center - star (a h) * (z - center) := by
  have hc : (2 : ℂ) * center = 1 := by norm_num [center, ← Complex.ofReal_mul]
  unfold g
  linear_combination -center * (a_add_star h) - hc

theorem images_in_strict_disk (h : ℝ) (z : ℂ) (h₀ : 0 ≤ h) (h₁ : h ≤ 9 / 20)
    (hz : ‖z - center‖ ≤ (103 / 100 : ℝ)) :
    ‖f h z - center‖ < (103 / 100 : ℝ) ∧ ‖g h z - center‖ < (103 / 100 : ℝ) := by
  have hc : ‖center‖ = (1 / 2 : ℝ) := by norm_num [center, Complex.norm_real]
  have ha := a_norm_lt h h₀ h₁
  have hstar : ‖star (a h)‖ = ‖a h‖ := by simp
  have hb : ‖a h‖ * ‖z - center‖ + ‖a h‖ * (1 / 2 : ℝ) < (103 / 100 : ℝ) := by
    calc
      _ = ‖a h‖ * (‖z - center‖ + 1 / 2) := by ring
      _ ≤ ‖a h‖ * (103 / 100 + 1 / 2) := by gcongr
      _ < 103 / 100 := by nlinarith
  constructor
  · rw [f_center_decomp]
    refine (norm_sub_le _ _).trans_lt ?_
    rwa [norm_mul, norm_mul, hstar, hc]
  · rw [g_center_decomp]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, hstar, hc, add_comm]
    exact hb

noncomputable def stage (h : ℝ) : ℕ → Set ℂ
  | 0 => (fun t : ℝ => (t : ℂ)) '' Set.Icc 0 1
  | n + 1 => f h '' stage h n ∪ g h '' stage h n

theorem all_stages_in_disk (h : ℝ) (h₀ : 0 ≤ h) (h₁ : h ≤ 9 / 20) (n : ℕ)
    {z : ℂ} (hz : z ∈ stage h n) :
    ‖z - center‖ ≤ (103 / 100 : ℝ) := by
  induction n generalizing z with
  | zero =>
    obtain ⟨t, ht, rfl⟩ := hz
    rw [center, ← Complex.ofReal_sub, Complex.norm_real]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  | succ n ih =>
    change z ∈ f h '' stage h n ∪ g h '' stage h n at hz
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact (images_in_strict_disk h w h₀ h₁ (ih hw)).1.le
    · exact (images_in_strict_disk h w h₀ h₁ (ih hw)).2.le

end DragonCertificate

#print axioms DragonCertificate.transform_degree_le
#print axioms DragonCertificate.transform_eval
#print axioms DragonCertificate.homogEval_div
#print axioms DragonCertificate.transform_homog_interior
#print axioms DragonCertificate.transform_homog_closed
#print axioms DragonCertificate.open_pos_of_transform
#print axioms DragonCertificate.left_endpoint_coeff
#print axioms DragonCertificate.right_endpoint_coeff
#print axioms DragonCertificate.closed_nonneg_of_transform
#print axioms DragonCertificate.closed_pos_of_transform
#print axioms DragonCertificate.a_norm_lt
#print axioms DragonCertificate.a_add_star
#print axioms DragonCertificate.f_center_decomp
#print axioms DragonCertificate.g_center_decomp
#print axioms DragonCertificate.images_in_strict_disk
#print axioms DragonCertificate.all_stages_in_disk
#print axioms DragonCertificate.affineCleared_degree
#print axioms DragonCertificate.transform_affineCleared
#print axioms DragonCertificate.power_transform_coeff
#print axioms DragonCertificate.choose_fact_reweight
#print axioms DragonCertificate.codeWeight_eq
#print axioms DragonCertificate.code_sign_interval
#print axioms DragonCertificate.affine_power_coeff
#print axioms DragonCertificate.affineCleared_expanded
#print axioms DragonCertificate.affineCleared_coeff
