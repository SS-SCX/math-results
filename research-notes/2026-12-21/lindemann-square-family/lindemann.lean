import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace LindemannSquareScalar
noncomputable section

def quartic (s m x : ℝ) : ℝ := x^4-x^2*s+m^2
def delta (s m : ℝ) : ℝ := Real.sqrt (s^2-4*m^2)
def upperRoot (s m : ℝ) : ℝ := (s+delta s m)/2
def lowerRoot (s m : ℝ) : ℝ := (s-delta s m)/2

theorem root_data (s m : ℝ) (hs : 0 ≤ s) (hm : |m| ≤ s/2) :
    0 ≤ lowerRoot s m ∧ lowerRoot s m ≤ upperRoot s m ∧
    upperRoot s m+lowerRoot s m=s ∧ upperRoot s m*lowerRoot s m=m^2 := by
  have hb : 0 ≤ s^2-4*m^2 := by
    have hh : |m|^2 ≤ (s/2)^2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hq : (delta s m)^2 = s^2-4*m^2 := Real.sq_sqrt hb
  have hb' : 0 ≤ delta s m := Real.sqrt_nonneg _
  have hl : delta s m ≤ s := by
    unfold delta
    apply (Real.sqrt_le_left hs).2
    nlinarith only [sq_nonneg m]
  unfold upperRoot lowerRoot
  refine ⟨by linarith only [hl], by linarith only [hb'], by ring, ?_⟩
  nlinarith only [hq]

theorem quartic_pointwise_factor (s m x : ℝ) (hs : 0 ≤ s) (hm : |m| ≤ s/2) :
    quartic s m x = (x^2-upperRoot s m)*(x^2-lowerRoot s m) := by
  obtain ⟨_,_,ha,hb⟩ := root_data s m hs hm
  unfold quartic
  linear_combination x^2*ha-hb

theorem four_real_factor (s m x : ℝ) (hs : 0 ≤ s) (hm : |m| ≤ s/2) :
    quartic s m x =
      (x-Real.sqrt (upperRoot s m))*(x+Real.sqrt (upperRoot s m))*
      (x-Real.sqrt (lowerRoot s m))*(x+Real.sqrt (lowerRoot s m)) := by
  obtain ⟨hl,hlu,_,_⟩ := root_data s m hs hm
  have hu' := Real.sq_sqrt (hl.trans hlu)
  have hl' := Real.sq_sqrt hl
  rw [quartic_pointwise_factor s m x hs hm]
  symm
  calc
    _ = (x^2-(Real.sqrt (upperRoot s m))^2)*(x^2-(Real.sqrt (lowerRoot s m))^2) := by ring
    _ = _ := by rw [hu',hl']

def beta (l t : ℝ) : ℝ := 1-t^2+l^2*t^4
def beta1 (l t : ℝ) : ℝ := -2*t+4*l^2*t^3
def beta2 (l t : ℝ) : ℝ := -2+12*l^2*t^2
def U (l t : ℝ) : ℝ := (beta l t)^(1/4 : ℝ)

theorem eigenray_beta (l t : ℝ) : quartic (t^2) (l*t^2) 1 = beta l t := by
  unfold quartic beta
  ring

theorem lambda_square_gt (l : ℝ) (hl : 1/2 < |l|) : 1/4 < l^2 := by
  have h := pow_lt_pow_left₀ hl (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (2:ℕ) ≠ 0)
  rw [sq_abs] at h
  norm_num at h
  exact h

theorem beta_complete_square (l t : ℝ) (hl : l ≠ 0) :
    beta l t = l^2*(t^2-1/(2*l^2))^2+1-1/(4*l^2) := by
  unfold beta
  field_simp
  ring

theorem beta_globally_positive (l t : ℝ) (hl : 1/2 < |l|) : 0 < beta l t := by
  have hsq := lambda_square_gt l hl
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hsq
  have hpos : 0 < 4*l^2 := by positivity
  have h1 : 1/(4*l^2) < 1 := (div_lt_iff₀ hpos).2 (by linarith)
  have h2 : 0 ≤ l^2*(t^2-1/(2*l^2))^2 := by positivity
  rw [beta_complete_square l t hl0]
  linarith only [h1,h2]

theorem beta_derivative (l t : ℝ) : HasDerivAt (beta l) (beta1 l t) t := by
  have h := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_pow 2 t)).add
    ((hasDerivAt_pow 4 t).const_mul (l^2))
  convert h using 1
  unfold beta1
  norm_num
  ring

theorem beta1_derivative (l t : ℝ) : HasDerivAt (beta1 l) (beta2 l t) t := by
  have h := ((hasDerivAt_id t).const_mul (-2:ℝ)).add
    ((hasDerivAt_pow 3 t).const_mul (4*l^2))
  convert h using 1
  unfold beta2
  norm_num
  ring

theorem turning_derivatives (l t : ℝ) (hl : l ≠ 0) (ht : t^2=1/(2*l^2)) :
    beta1 l t=0 ∧ beta2 l t=4 := by
  have h : t^2*(2*l^2)=1 := (eq_div_iff (by positivity : 2*l^2 ≠ 0)).mp ht
  unfold beta1 beta2
  constructor
  · linear_combination 2*t*h
  · nlinarith only [h]

theorem U_derivative (l t : ℝ) (hl : 1/2 < |l|) :
    HasDerivAt (U l) ((1/4 : ℝ)*(beta l t)^(-3/4 : ℝ)*beta1 l t) t := by
  have hp := beta_globally_positive l t hl
  have hh := (Real.hasDerivAt_rpow_const (p:=(1/4:ℝ)) (Or.inl hp.ne')).comp t (beta_derivative l t)
  convert hh using 1
  norm_num

theorem U_turning_second_derivative (l t : ℝ) (hl : 1/2 < |l|) (ht : t^2=1/(2*l^2)) :
    deriv (deriv (U l)) t = (beta l t)^(-3/4 : ℝ) := by
  have hp := beta_globally_positive l t hl
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  obtain ⟨hb1,hb2⟩ := turning_derivatives l t hl0 ht
  have hU : deriv (U l) = fun s => (1/4 : ℝ)*(beta l s)^(-3/4 : ℝ)*beta1 l s :=
    funext (fun s => (U_derivative l s hl).deriv)
  rw [hU]
  have hh := (Real.hasDerivAt_rpow_const (p:=(-3/4:ℝ)) (Or.inl hp.ne')).comp t (beta_derivative l t)
  have h := ((hh.const_mul (1/4:ℝ)).mul (beta1_derivative l t)).deriv
  simp only [Function.comp_apply] at h
  rw [h,hb1,hb2]
  ring

theorem negative_metric_at_turning (l t : ℝ) (hl : 1/2 < |l|) (ht : t^2=1/(2*l^2)) :
    0 < deriv (deriv (U l)) t ∧
      -(deriv (deriv (U l)) t)/U l t = -1/beta l t ∧
      -(deriv (deriv (U l)) t)/U l t < 0 := by
  have hp := beta_globally_positive l t hl
  have hh := U_turning_second_derivative l t hl ht
  have hv : -(deriv (deriv (U l)) t)/U l t = -1/beta l t := by
    rw [hh,U,neg_div, ← Real.rpow_sub hp]
    rw [show (-3/4:ℝ)-1/4 = -1 by norm_num, Real.rpow_neg_one]
    ring
  refine ⟨hh.symm ▸ Real.rpow_pos_of_pos hp _, hv, ?_⟩
  rw [hv]
  exact div_neg_of_neg_of_pos (by norm_num) hp

theorem positive_parameter_metric_obstruction (l : ℝ) (hl : 1/2 < |l|) :
    ∃ t>0, t^2=1/(2*l^2) ∧ -(deriv (deriv (U l)) t)/U l t < 0 := by
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have hs : 0 < 1/(2*l^2) := by positivity
  refine ⟨Real.sqrt (1/(2*l^2)), Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le, ?_⟩
  exact (negative_metric_at_turning l _ hl (Real.sq_sqrt hs.le)).2.2

theorem four_root_comparison (m a b M : ℝ)
    (ha : m ≤ a ∧ a ≤ M) (hb : m ≤ b ∧ b ≤ M) (hz : m+a+b+M=0) :
    (M-m)^2/2 ≤ m^2+a^2+b^2+M^2 ∧
      m^2+a^2+b^2+M^2 ≤ (M-m)^2 := by
  have hA := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)
  have hB := mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)
  have hZ : (M+m)*(m+a+b+M)=0 := by rw [hz,mul_zero]
  constructor
  · nlinarith only [sq_nonneg (M+m),sq_nonneg a,sq_nonneg b]
  · nlinarith only [hA,hB,hZ,sq_nonneg (M+m)]

theorem sharp_four_root_examples (r : ℝ) :
    (-r)^2+0^2+0^2+r^2=(r-(-r))^2/2 ∧
    (-r)^2+(-r)^2+r^2+r^2=(r-(-r))^2 := by
  constructor <;> ring

#print axioms root_data
#print axioms quartic_pointwise_factor
#print axioms four_real_factor
#print axioms eigenray_beta
#print axioms lambda_square_gt
#print axioms beta_complete_square
#print axioms beta_globally_positive
#print axioms beta_derivative
#print axioms beta1_derivative
#print axioms turning_derivatives
#print axioms U_derivative
#print axioms U_turning_second_derivative
#print axioms negative_metric_at_turning
#print axioms positive_parameter_metric_obstruction
#print axioms four_root_comparison
#print axioms sharp_four_root_examples

end
end LindemannSquareScalar
