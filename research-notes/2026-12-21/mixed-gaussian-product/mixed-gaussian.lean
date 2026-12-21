import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped BigOperators
open MeasureTheory Filter Finset

namespace LanOuimetSun

variable {ι Ω : Type*} [MeasurableSpace Ω]

theorem weighted_rpow_chain (I : Finset ι) (w z : ι → ℝ) {p : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = 1) (hz : ∀ i ∈ I, 0 ≤ z i) :
    (∏ i ∈ I, z i ^ (p * w i)) ≤ (∑ i ∈ I, w i * z i ^ p) ∧
    (∑ i ∈ I, w i * z i ^ p) ≤ (∑ i ∈ I, w i * z i) ^ p := by
  constructor
  · calc
      (∏ i ∈ I, z i ^ (p * w i)) = ∏ i ∈ I, (z i ^ p) ^ w i := by
        apply Finset.prod_congr rfl
        intro i hi
        exact Real.rpow_mul (hz i hi) _ _
      _ ≤ ∑ i ∈ I, w i * z i ^ p :=
        Real.geom_mean_le_arith_mean_weighted I w (fun i => z i ^ p) hw hs
          fun i hi => Real.rpow_nonneg (hz i hi) _
  · have hpInv : 1 ≤ p⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hp).2 (by simpa using hp₁)
    have invPos : 0 < p⁻¹ := inv_pos.mpr hp
    have hA : 0 ≤ ∑ i ∈ I, w i * z i ^ p :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.rpow_nonneg (hz i hi) _)
    have hB : 0 ≤ ∑ i ∈ I, w i * z i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hz i hi)
    have h := (convexOn_rpow hpInv).map_sum_le (t := I)
      (w := w) (p := fun i => z i ^ p) hw hs (fun i hi => Real.rpow_nonneg (hz i hi) p)
    simp only [smul_eq_mul] at h
    rw [show (∑ i ∈ I, w i * (z i ^ p) ^ p⁻¹) = (∑ i ∈ I, w i * z i) by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.rpow_rpow_inv (hz i hi) hp.ne']] at h
    exact (Real.rpow_le_rpow_iff hA (Real.rpow_nonneg hB _) invPos).1
      (by rwa [Real.rpow_rpow_inv hB hp.ne'])

theorem rpow_finset_sum_le (I : Finset ι) (z : ι → ℝ) {p : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hz : ∀ i ∈ I, 0 ≤ z i) :
    (∑ i ∈ I, z i) ^ p ≤ ∑ i ∈ I, z i ^ p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert i I hi IH =>
      have hzi := hz i (Finset.mem_insert_self i I)
      have hzI (j) (hj : j ∈ I) := hz j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      exact (Real.rpow_add_le_add_rpow hzi (Finset.sum_nonneg hzI) hp.le hp₁).trans
        (add_le_add_left (IH hzI) _)

theorem gauge_majorant (I : Finset ι) (w z : ι → ℝ) {p : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = 1) (hz : ∀ i ∈ I, 0 ≤ z i) :
    (∑ i ∈ I, w i * z i) ^ p ≤ ∑ i ∈ I, z i ^ p := by
  have hw₁ (i) (hi : i ∈ I) : w i ≤ 1 :=
    hs ▸ Finset.single_le_sum (fun j hj => hw j hj) hi
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hz i hi))
    (Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (hz i hi) (hw₁ i hi)) hp.le).trans ?_
  exact rpow_finset_sum_le I z hp hp₁ hz

theorem mixed_integral_transfer (μ : Measure Ω) (I : Finset ι) (w : ι → ℝ)
    (W : Ω → ℝ) (X : ι → Ω → ℝ) {p : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∑ i ∈ I, w i = 1) (hnW : ∀ᵐ x ∂μ, 0 ≤ W x) (hW : Integrable W μ)
    (hmX : ∀ i ∈ I, AEMeasurable (X i) μ)
    (hX : ∀ i ∈ I, Integrable (fun x => |X i x| ^ p) μ)
    (hWX : ∀ i ∈ I, Integrable (fun x => W x * |X i x| ^ p) μ)
    (hSingleton : ∀ i ∈ I, (∫ x, W x * |X i x| ^ p ∂μ) ≤
      (∫ x, W x ∂μ) * (∫ x, |X i x| ^ p ∂μ)) :
    let P := fun x => ∏ i ∈ I, |X i x| ^ (p * w i)
    let G := fun x => (∑ i ∈ I, w i * |X i x|) ^ p
    Integrable (fun x => W x * P x) μ ∧ Integrable G μ ∧
    Integrable (fun x => W x * G x) μ ∧
    (∫ x, W x * P x ∂μ) ≤ (∫ x, W x ∂μ) * (∑ i ∈ I, w i * (∫ x, |X i x| ^ p ∂μ)) ∧
    (∫ x, W x ∂μ) * (∑ i ∈ I, w i * (∫ x, |X i x| ^ p ∂μ)) ≤
      (∫ x, W x ∂μ) * (∫ x, G x ∂μ) := by
  dsimp only
  let P := fun x => ∏ i ∈ I, |X i x| ^ (p * w i)
  let G := fun x => (∑ i ∈ I, w i * |X i x|) ^ p
  let A := fun x => ∑ i ∈ I, w i * |X i x| ^ p
  change Integrable (fun x => W x * P x) μ ∧ Integrable G μ ∧
    Integrable (fun x => W x * G x) μ ∧
    (∫ x, W x * P x ∂μ) ≤ (∫ x, W x ∂μ) * (∑ i ∈ I, w i * (∫ x, |X i x| ^ p ∂μ)) ∧
    (∫ x, W x ∂μ) * (∑ i ∈ I, w i * (∫ x, |X i x| ^ p ∂μ)) ≤
      (∫ x, W x ∂μ) * (∫ x, G x ∂μ)
  have hP₀ (x : Ω) : 0 ≤ P x := Finset.prod_nonneg
    (fun i _ => Real.rpow_nonneg (abs_nonneg (X i x)) _)
  have hG₀ (x : Ω) : 0 ≤ G x := Real.rpow_nonneg
    (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (abs_nonneg (X i x))) _
  have hPA (x : Ω) : P x ≤ A x := (weighted_rpow_chain I w
    (fun i => |X i x|) hp hp₁ hw hs fun i _ => abs_nonneg (X i x)).1
  have hAG (x : Ω) : A x ≤ G x := (weighted_rpow_chain I w
    (fun i => |X i x|) hp hp₁ hw hs fun i _ => abs_nonneg (X i x)).2
  have hGmajor (x : Ω) : G x ≤ ∑ i ∈ I, |X i x| ^ p :=
    gauge_majorant I w (fun i => |X i x|) hp hp₁ hw hs (fun i _ => abs_nonneg (X i x))
  have hPm : AEMeasurable P μ := Finset.aemeasurable_prod I fun i hi =>
    (Real.continuous_rpow_const (mul_nonneg hp.le (hw i hi))).measurable.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hmX i hi))
  have hGm : AEMeasurable G μ :=
    (Real.continuous_rpow_const hp.le).measurable.comp_aemeasurable
      (Finset.aemeasurable_sum I fun i hi => aemeasurable_const.mul (continuous_abs.measurable.comp_aemeasurable (hmX i hi)))
  have hAI : Integrable A μ := integrable_finset_sum _ fun i hi => (hX i hi).const_mul _
  have hWI_sum : Integrable (fun x => ∑ i ∈ I, w i * (W x * |X i x| ^ p)) μ :=
    integrable_finset_sum _ fun i hi => (hWX i hi).const_mul _
  have hWsum (x : Ω) : W x * A x = ∑ i ∈ I, w i * (W x * |X i x| ^ p) := by
    dsimp only [A]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hWAI : Integrable (fun x => W x * A x) μ := hWI_sum.congr
    (ae_of_all _ fun x => (hWsum x).symm)
  have hWPI : Integrable (fun x => W x * P x) μ := by
    apply hWAI.mono' (hW.aemeasurable.mul hPm).aestronglyMeasurable
    filter_upwards [hnW] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (hP₀ x))]
    exact mul_le_mul_of_nonneg_left (hPA x) hx
  have hGI : Integrable G μ := by
    apply (integrable_finset_sum I hX).mono' hGm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ x)]
    exact hGmajor x
  have hWGI : Integrable (fun x => W x * G x) μ := by
    apply (integrable_finset_sum I hWX).mono' (hW.aemeasurable.mul hGm).aestronglyMeasurable
    filter_upwards [hnW] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (hG₀ x)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hGmajor x) hx
  have hIntA : (∫ x, A x ∂μ) = ∑ i ∈ I, w i * (∫ x, |X i x| ^ p ∂μ) := by
    dsimp only [A]
    rw [integral_finset_sum I (fun i hi => (hX i hi).const_mul (w i))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_const_mul _ _
  have hIntWA : (∫ x, W x * A x ∂μ) =
        ∑ i ∈ I, w i * (∫ x, W x * |X i x| ^ p ∂μ) := by
    simp_rw [hWsum]
    rw [integral_finset_sum I (fun i hi => (hWX i hi).const_mul (w i))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_const_mul _ _
  refine ⟨hWPI, hGI, hWGI, ?_, ?_⟩
  · calc
      (∫ x, W x * P x ∂μ) ≤ (∫ x, W x * A x ∂μ) :=
        integral_mono_ae hWPI hWAI (hnW.mono fun x hx => mul_le_mul_of_nonneg_left (hPA x) hx)
      _ = ∑ i ∈ I, w i * (∫ x, W x * |X i x| ^ p ∂μ) := hIntWA
      _ ≤ ∑ i ∈ I, w i * ((∫ x, W x ∂μ) * (∫ x, |X i x| ^ p ∂μ)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hSingleton i hi) (hw i hi)
      _ = (∫ x, W x ∂μ) * (∑ i ∈ I, w i * (∫ x, |X i x| ^ p ∂μ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  · rw [← hIntA]
    exact mul_le_mul_of_nonneg_left (integral_mono hAI hGI hAG) (integral_nonneg_of_ae hnW)


theorem mixed_integral_normalized_exponents (μ : Measure Ω) (I : Finset ι) (ν : ι → ℝ)
    (W : Ω → ℝ) (X : ι → Ω → ℝ)
    (hν : ∀ i ∈ I, 0 ≤ ν i) (hT : 0 < ∑ i ∈ I, ν i) (hT' : ∑ i ∈ I, ν i ≤ 1 / 2)
    (hnW : ∀ᵐ x ∂μ, 0 ≤ W x) (hW : Integrable W μ)
    (hmX : ∀ i ∈ I, AEMeasurable (X i) μ)
    (hX : ∀ i ∈ I, Integrable (fun x => |X i x| ^ (2 * ∑ j ∈ I, ν j)) μ)
    (hWX : ∀ i ∈ I, Integrable (fun x => W x * |X i x| ^ (2 * ∑ j ∈ I, ν j)) μ)
    (hSingleton : ∀ i ∈ I, (∫ x, W x * |X i x| ^ (2 * ∑ j ∈ I, ν j) ∂μ) ≤
      (∫ x, W x ∂μ) * (∫ x, |X i x| ^ (2 * ∑ j ∈ I, ν j) ∂μ)) :
    (∫ x, W x * (∏ i ∈ I, |X i x| ^ (2 * ν i)) ∂μ) ≤
      (∫ x, W x ∂μ) *
        (∫ x, (∑ i ∈ I, (ν i / (∑ j ∈ I, ν j)) * |X i x|) ^ (2 * ∑ j ∈ I, ν j) ∂μ) := by
  let T := ∑ j ∈ I, ν j
  let w := fun i => ν i / T
  have hT₀ : 0 < T := hT
  have hT₁ : 2 * T ≤ 1 := by change 2 * (∑ i ∈ I, ν i) ≤ 1; linarith
  have hs : ∑ i ∈ I, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact div_self hT₀.ne'
  have hw (i : ι) (hi : i ∈ I) : 0 ≤ w i := div_nonneg (hν i hi) hT₀.le
  obtain ⟨_, _, _, h1, h2⟩ := mixed_integral_transfer μ I w W X
    (mul_pos (by norm_num) hT₀) hT₁ hw hs hnW hW hmX hX hWX hSingleton
  have he (i : ι) : (2 * T) * w i = 2 * ν i := by
    dsimp only [w]
    field_simp [hT₀.ne']
    ring
  simpa only [he] using h1.trans h2

end LanOuimetSun

#print axioms LanOuimetSun.weighted_rpow_chain
#print axioms LanOuimetSun.rpow_finset_sum_le
#print axioms LanOuimetSun.gauge_majorant
#print axioms LanOuimetSun.mixed_integral_transfer
#print axioms LanOuimetSun.mixed_integral_normalized_exponents
