import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter

namespace BremontFiniteTransform

noncomputable section

variable {ι : Type*}

def productRatio (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  (∏ i ∈ s, (1 - y i)) / (∏ i ∈ s, (1 - x i))

theorem single_ratio_defect (x y : ℝ) (hx : 1 - x ≠ 0) :
    (1 - y) / (1 - x) = 1 + (x - y) / (1 - x) := by
  field_simp [hx]

theorem single_ratio_bounds (x y ξ a : ℝ)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hx : a ≤ 1 - x)
    (hδ : 0 ≤ x - y) (hδξ : x - y ≤ ξ) :
    1 ≤ (1 - y) / (1 - x) ∧ (1 - y) / (1 - x) ≤ 1 + ξ / a := by
  have hpos := lt_of_lt_of_le ha hx
  have h0 := div_nonneg hδ hpos.le
  rw [single_ratio_defect x y hpos.ne']
  refine ⟨by linarith, ?_⟩
  apply add_le_add_left
  exact (div_le_div_of_nonneg_right hδξ hpos.le).trans
    (div_le_div_of_nonneg_left hξ ha hx)

theorem product_ratio_eq_prod (s : Finset ι) (x y : ι → ℝ) :
    productRatio s x y = ∏ i ∈ s, (1 - y i) / (1 - x i) := by
  rw [productRatio, Finset.prod_div_distrib]

theorem product_ratio_bounds (s : Finset ι) (x y : ι → ℝ) (ξ a : ℝ)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hx : ∀ i ∈ s, a ≤ 1 - x i)
    (hδ : ∀ i ∈ s, 0 ≤ x i - y i) (hδξ : ∀ i ∈ s, x i - y i ≤ ξ) :
    1 ≤ productRatio s x y ∧ productRatio s x y ≤ (1 + ξ / a)^s.card := by
  have h (i : ι) (hi : i ∈ s) :=
    single_ratio_bounds (x i) (y i) ξ a ha hξ (hx i hi) (hδ i hi) (hδξ i hi)
  rw [product_ratio_eq_prod]
  constructor
  · calc
      (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i hi => (h i hi).1)
  · calc
      _ ≤ ∏ _i ∈ s, (1 + ξ / a) :=
        Finset.prod_le_prod (fun i hi => zero_le_one.trans (h i hi).1) (fun i hi => (h i hi).2)
      _ = _ := by simp

theorem actual_defect_product (s : Finset ι) (φ ψ : ι → ℝ) (z ξ a : ℝ)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hx : ∀ i ∈ s, a ≤ 1 - φ i)
    (hδ : ∀ i ∈ s, 0 ≤ φ i - z * ψ i) (hδξ : ∀ i ∈ s, φ i - z * ψ i ≤ ξ) :
    1 ≤ (∏ i ∈ s, (1 - z * ψ i)) / (∏ i ∈ s, (1 - φ i)) ∧
      (∏ i ∈ s, (1 - z * ψ i)) / (∏ i ∈ s, (1 - φ i)) ≤ (1 + ξ / a)^s.card :=
  product_ratio_bounds s φ (fun i => z * ψ i) ξ a ha hξ hx hδ hδξ

theorem product_ratio_exp_upper (s : Finset ι) (x y : ι → ℝ) (ξ a : ℝ)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hx : ∀ i ∈ s, a ≤ 1 - x i)
    (hδ : ∀ i ∈ s, 0 ≤ x i - y i) (hδξ : ∀ i ∈ s, x i - y i ≤ ξ) :
    productRatio s x y ≤ Real.exp ((s.card : ℝ) * (ξ / a)) := by
  refine (product_ratio_bounds s x y ξ a ha hξ hx hδ hδξ).2.trans ?_
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · positivity
  · simpa only [add_comm] using Real.add_one_le_exp (ξ / a)

theorem product_ratio_tendsto_one
    (s : ℕ → Finset ι) (x y : ℕ → ι → ℝ) (ξ a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (hξ : ∀ n, 0 ≤ ξ n)
    (hx : ∀ n i, i ∈ s n → a n ≤ 1 - x n i)
    (hδ : ∀ n i, i ∈ s n → 0 ≤ x n i - y n i)
    (hδξ : ∀ n i, i ∈ s n → x n i - y n i ≤ ξ n)
    (hsmall : Tendsto (fun n => ((s n).card : ℝ) * (ξ n / a n)) atTop (𝓝 0)) :
    Tendsto (fun n => productRatio (s n) (x n) (y n)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n => Real.exp (((s n).card : ℝ) * (ξ n / a n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hsmall
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun n => (product_ratio_bounds (s n) (x n) (y n) (ξ n) (a n)
      (ha n) (hξ n) (hx n) (hδ n) (hδξ n)).1)
    (fun n => product_ratio_exp_upper (s n) (x n) (y n) (ξ n) (a n)
      (ha n) (hξ n) (hx n) (hδ n) (hδξ n))

theorem complement_factor (t V : ℝ) (hd : 1 + (1 - t) * V ≠ 0) :
    1 - t / (1 + (1 - t) * V) =
      (1 - t) * (1 + V) / (1 + (1 - t) * V) := by
  field_simp [hd]; ring

theorem complement_factor_actual (z φ V : ℝ) (ht : z * φ ≤ 1) (hV : 0 ≤ V) :
    1 - z * φ / (1 + (1 - z * φ) * V) =
      (1 - z * φ) * (1 + V) / (1 + (1 - z * φ) * V) := by
  have hp := mul_nonneg (sub_nonneg.mpr ht) hV
  apply complement_factor
  linarith

theorem complement_normalization (t V : ℝ) (ht : t < 1) (hV : 0 ≤ V) :
    (1 - t / (1 + (1 - t) * V)) / (1 - t) =
      (1 + V) / (1 + (1 - t) * V) := by
  have h1 := (sub_pos.mpr ht : 0 < 1 - t)
  have hV' := mul_nonneg h1.le hV
  have hd : 1 + (1 - t) * V ≠ 0 := by linarith
  rw [complement_factor t V hd]
  field_simp [hd, h1.ne']; ring

theorem complement_reciprocal (t V : ℝ) (ht : t < 1) (hV : 0 ≤ V) :
    (1 - t / (1 + (1 - t) * V))⁻¹ = ((1 - t)⁻¹ + V) / (1 + V) := by
  have h1 := (sub_pos.mpr ht : 0 < 1 - t)
  have hV' := mul_nonneg h1.le hV
  have hd : 1 + (1 - t) * V ≠ 0 := by linarith
  have hVm : 1 + V ≠ 0 := by linarith
  rw [complement_factor t V hd]
  field_simp [hd, h1.ne', hVm]; ring

#print axioms single_ratio_defect
#print axioms single_ratio_bounds
#print axioms product_ratio_eq_prod
#print axioms product_ratio_bounds
#print axioms actual_defect_product
#print axioms product_ratio_exp_upper
#print axioms product_ratio_tendsto_one
#print axioms complement_factor
#print axioms complement_factor_actual
#print axioms complement_normalization
#print axioms complement_reciprocal

end

end BremontFiniteTransform
