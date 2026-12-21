import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace GomezMemoliScalar
noncomputable section

def cap (c : ℝ) : ℝ := (1-c)/(1+c)
def denominator (a b : ℝ) : ℝ := Real.sqrt ((1+a^2)*(1+b^2))
def normalDot (a b z : ℝ) : ℝ := (z-a*b)/denominator a b
def angularLower (c r m A : ℝ) : ℝ :=
  1 - 2*(m*Real.sqrt (1-c^2*(1+A)) - r*c*Real.sqrt (1+A))^2

theorem denominator_pos (a b : ℝ) : 0 < denominator a b := by
  exact Real.sqrt_pos.2 (by positivity)

theorem denominator_lower (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1+a*b ≤ denominator a b := by
  unfold denominator
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  nlinarith only [sq_nonneg (a-b)]

theorem cross_product_le (a b z c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hz : z ≤ 1) (hdot : c ≤ normalDot a b z) : a*b ≤ cap c := by
  have h := (le_div_iff₀ (denominator_pos a b)).1 hdot
  have hh := mul_le_mul_of_nonneg_left (denominator_lower a b ha hb) hc
  unfold cap
  apply (le_div_iff₀ (show 0 < 1+c by linarith)).2
  linarith only [h, hh, hz]

theorem one_matched_product_le (a b d e q : ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (h1 : a*e ≤ q) (h2 : d*b ≤ q) : a*b ≤ q ∨ d*e ≤ q := by
  have h := mul_le_mul h1 h2 (mul_nonneg hd hb) hq
  have hprod : (a*e)*(d*b) = (a*b)*(d*e) := by ring
  rw [hprod] at h
  by_contra hn
  push_neg at hn
  exact (not_lt_of_ge h)
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hn.1 hn.2.le hq
      (lt_of_le_of_lt hq hn.2))

theorem radical_feasible (c A : ℝ) (hc : 0 ≤ c) (hc₁ : c ≤ 1/4)
    (hA : 0 ≤ A) (hcap : A ≤ cap c) :
    0 < 1-c^2*(1+A) := by
  have hcap₁ : cap c ≤ 1 := by
    unfold cap
    apply (div_le_iff₀ (show 0 < 1+c by linarith)).2
    linarith
  have hC : c^2 ≤ (1/4 : ℝ)^2 := by gcongr
  have hS : 1+A ≤ 2 := by linarith
  have hp := mul_le_mul hC hS (show 0 ≤ 1+A by linarith) (show 0 ≤ (1/4 : ℝ)^2 by positivity)
  linarith only [hp]

theorem exact_margin (c r m S : ℝ) (hrel : r^2+m^2=1) :
    (1+c)*(r^2-S*(r^2*c^2 + m^2*(1-c)^2)) =
      (1-c)*(3*r^2-2*(1-c)) +
        (2-(1+c)*S)*(r^2*c^2+m^2*(1-c)^2) := by
  linear_combination -2*(1-c)^2*hrel

theorem strict_angle_algebra (c r m A : ℝ)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1/4) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hrel : r^2+m^2=1) (hlarge : 2*(1-c)/3 < r^2)
    (hA : 0 ≤ A) (hcap : A ≤ cap c) :
    1-2*r^2+2*m^2*A < angularLower c r m A := by
  let S := 1+A
  have hS : 0 < S := by dsimp [S]; linarith
  have hrad := radical_feasible c A hc hc₁ hA hcap
  let R := Real.sqrt (1-c^2*S)
  let U := Real.sqrt S
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hR : R^2 = 1-c^2*S := Real.sq_sqrt hrad.le
  have hU : U^2 = S := Real.sq_sqrt hS.le
  have hcp : 0 < 1+c := by linarith
  have hcm : 0 < 1-c := by linarith
  have hlim : 0 ≤ 2-(1+c)*S := by
    unfold cap at hcap
    have hh := (le_div_iff₀ hcp).1 hcap
    dsimp [S]
    nlinarith only [hh]
  have hmargin : 0 < r^2-S*(r^2*c^2+m^2*(1-c)^2) := by
    have hv : 0 < (1-c)*(3*r^2-2*(1-c)) :=
      mul_pos hcm (by linarith only [hlarge])
    have hnon : 0 ≤ (2-(1+c)*S)*(r^2*c^2+m^2*(1-c)^2) := by positivity
    have hh : 0 < (1+c)*(r^2-S*(r^2*c^2+m^2*(1-c)^2)) := by
      rw [exact_margin c r m S hrel]
      exact add_pos_of_pos_of_nonneg hv hnon
    exact (mul_pos_iff_of_pos_left hcp).1 hh
  have hdiff : (r*R)^2 - (m*(1-c)*U)^2 =
      r^2-S*(r^2*c^2+m^2*(1-c)^2) := by
    rw [mul_pow, mul_pow, mul_pow, hR, hU]
    ring
  have hsquares : (m*(1-c)*U)^2 < (r*R)^2 := by linarith only [hdiff, hmargin]
  have hplain : m*(1-c)*U < r*R :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsquares
  have hplus : m*U < r*R+m*c*U := by linarith only [hplain]
  have hsq2 : (m*U)^2 < (r*R+m*c*U)^2 := by
    exact pow_lt_pow_left₀ hplus (by positivity) (by norm_num)
  rw [mul_pow, hU] at hsq2
  have hid : (m*R-r*c*U)^2+(r*R+m*c*U)^2 = 1 := by
    calc
      _ = (r^2+m^2)*(R^2+c^2*U^2) := by ring
      _ = 1 := by rw [hrel,hR,hU]; ring
  have hfin : (m*R-r*c*U)^2 < r^2-m^2*A := by
    change m^2*(1+A) < (r*R+m*c*U)^2 at hsq2
    nlinarith only [hid, hsq2, hrel]
  change 1-2*r^2+2*m^2*A < 1-2*(m*R-r*c*U)^2
  linarith only [hfin]

theorem matched_dot_strict (c r m a b z : ℝ)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1/4) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hrel : r^2+m^2=1) (hlarge : 2*(1-c)/3 < r^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcap : a*b ≤ cap c)
    (hz : angularLower c r m (a*b) ≤ z) :
    1-2*r^2 < normalDot a b z := by
  have hneg : 1-2*r^2 < 0 := by linarith only [hlarge, hc₁]
  have hmul := mul_le_mul_of_nonpos_left (denominator_lower a b ha hb) hneg.le
  have h := (strict_angle_algebra c r m (a*b) hc hc₁ hr hm hrel hlarge (mul_nonneg ha hb) hcap).trans_le hz
  have heq : (1-2*r^2)*(1+a*b) = 1-2*r^2+2*m^2*(a*b)-a*b := by
    linear_combination -2*a*b*hrel
  unfold normalDot
  apply (lt_div_iff₀ (denominator_pos a b)).2
  rw [heq] at hmul
  linarith only [h, hmul]

theorem four_ratio_impossibility (c r m a b d e x y z w : ℝ)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1/4) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hrel : r^2+m^2=1) (hlarge : 2*(1-c)/3 < r^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hcross₁ : c ≤ normalDot a e z) (hcross₂ : c ≤ normalDot d b w)
    (hangle₁ : angularLower c r m (a*b) ≤ x)
    (hangle₂ : angularLower c r m (d*e) ≤ y)
    (hmatch₁ : normalDot a b x ≤ 1-2*r^2)
    (hmatch₂ : normalDot d e y ≤ 1-2*r^2) : False := by
  have hcap₀ : 0 ≤ cap c := div_nonneg (by linarith) (by linarith)
  have h1 := cross_product_le a e z c ha he hc hz hcross₁
  have h2 := cross_product_le d b w c hd hb hc hw hcross₂
  rcases one_matched_product_le a b d e (cap c) hb hd hcap₀ h1 h2 with h | h
  · exact (not_lt_of_ge hmatch₁)
      (matched_dot_strict c r m a b x hc hc₁ hr hm hrel hlarge ha hb h hangle₁)
  · exact (not_lt_of_ge hmatch₂)
      (matched_dot_strict c r m d e y hc hc₁ hr hm hrel hlarge hd he h hangle₂)


theorem squared_chord_parameters (b d : ℝ) (hb : 3/2 ≤ b^2) (hb₂ : b^2 ≤ 2)
    (hd : 0 ≤ d) (hbelow : d < 2) (hbad : (4/3)*b^2 < d^2) :
    let c := 1-b^2/2
    let r := d/2
    0 ≤ c ∧ c ≤ 1/4 ∧ 0 ≤ r ∧ r < 1 ∧ 2*(1-c)/3 < r^2 := by
  dsimp
  exact ⟨by linarith only [hb₂], by linarith only [hb], by linarith only [hd],
    by linarith only [hbelow], by nlinarith only [hbad]⟩

theorem endpoint_angular_lower (r m A : ℝ) (hrel : r^2+m^2=1) :
    angularLower 0 r m A = 2*r^2-1 := by
  simp [angularLower]
  nlinarith only [hrel]

theorem angular_boundary_equality (c r m : ℝ)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1/4) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hrel : r^2+m^2=1) (hboundary : r^2 = 2*(1-c)/3) :
    angularLower c r m (cap c) = 1-2*r^2+2*m^2*(cap c) := by
  let A := cap c
  let S := 1+A
  have hcp : 0 < 1+c := by linarith
  have hcm : 0 < 1-c := by linarith
  have hA : 0 ≤ A := div_nonneg hcm.le hcp.le
  have hS : 0 < S := by dsimp [S]; linarith
  have hrad := radical_feasible c A hc hc₁ hA (le_refl _)
  let R := Real.sqrt (1-c^2*S)
  let U := Real.sqrt S
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hR : R^2 = 1-c^2*S := Real.sq_sqrt hrad.le
  have hU : U^2 = S := Real.sq_sqrt hS.le
  have hlim : 2-(1+c)*S=0 := by
    dsimp [S,A,cap]
    field_simp
    ring
  have hmarg : r^2-S*(r^2*c^2+m^2*(1-c)^2)=0 := by
    have hz := exact_margin c r m S hrel
    have hb : 3*r^2-2*(1-c)=0 := by linarith only [hboundary]
    rw [hlim,hb,zero_mul, mul_zero, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hcp.ne'
  have hdiff : (r*R)^2 - (m*(1-c)*U)^2 =
      r^2-S*(r^2*c^2+m^2*(1-c)^2) := by
    rw [mul_pow, mul_pow, mul_pow, hR, hU]
    ring
  have hsq : (r*R)^2 = (m*(1-c)*U)^2 := by linarith only [hdiff,hmarg]
  have he : r*R = m*(1-c)*U := by
    apply le_antisymm
    · exact le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) hsq.le
    · exact le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) hsq.ge
  have hadd : r*R+m*c*U = m*U := by linarith only [he]
  have hid : (m*R-r*c*U)^2+(r*R+m*c*U)^2 = 1 := by
    calc
      _ = (r^2+m^2)*(R^2+c^2*U^2) := by ring
      _ = 1 := by rw [hrel,hR,hU]; ring
  rw [hadd,mul_pow,hU] at hid
  change (m*R-r*c*U)^2+m^2*(1+A)=1 at hid
  change 1 - 2*(m*R-r*c*U)^2 = 1-2*r^2+2*m^2*A
  nlinarith only [hid,hrel]

#print axioms squared_chord_parameters
#print axioms endpoint_angular_lower
#print axioms angular_boundary_equality

#print axioms denominator_pos
#print axioms denominator_lower
#print axioms cross_product_le
#print axioms one_matched_product_le
#print axioms radical_feasible
#print axioms exact_margin
#print axioms strict_angle_algebra
#print axioms matched_dot_strict
#print axioms four_ratio_impossibility

end
end GomezMemoliScalar
