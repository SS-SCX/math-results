import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Polynomial
namespace GalvinSharpeBlocks

noncomputable def cubic (u v w : ℝ) : Polynomial ℝ :=
  C 1+C u*X^1+C v*X^2+C w*X^3

noncomputable def quartic (r s t u v : ℝ) : Polynomial ℝ :=
  C r+C s*X^1+C t*X^2+C u*X^3+C v*X^4

noncomputable def linear (a : ℝ) : Polynomial ℝ := C 1+C a*X

noncomputable def u (b q : ℝ) := 3*b+1+4*q
noncomputable def v (b : ℝ) := 3*b^2+2*b
noncomputable def w (b : ℝ) := (b+1)*b^2

noncomputable def main (b q : ℝ) : Polynomial ℝ :=
  (linear (b+1)*linear b)^2+C (4*q)*(X*linear (b+1))

noncomputable def C1 (b : ℝ) : Polynomial ℝ :=
  cubic (3*b+4) (3*(b+1)^2) ((b+1)^2*b)

def StrictInteriorLC (p : Polynomial ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < n → p.coeff j * p.coeff (j+2) < (p.coeff (j+1))^2

theorem cubic_lc_iff (u v w : ℝ) :
    StrictInteriorLC (cubic u v w) 2 ↔ v<u^2 ∧ u*w<v^2 := by
  unfold StrictInteriorLC
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp only [cubic,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C] at h0 h1
    norm_num at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩ j hj
    interval_cases j <;>
      simp only [cubic,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C,
        Nat.reduceAdd,↓reduceIte,zero_add,add_zero,one_mul] <;> norm_num <;> assumption

theorem main_cubic_first_det (b q : ℝ) :
    (u b q)^2-v b=6*b^2+4*b+1+8*q*(3*b+1)+16*q^2 := by
  unfold u v
  ring

theorem main_cubic_second_det (b q : ℝ) :
    (v b)^2-u b q*w b=b^2*(6*b^2+4*b-1+4*(1-q)*(b+1)) := by
  unfold u v w
  ring

theorem main_cubic_determinants {b q : ℝ} (hb : 1≤b) (hq : 0≤q) (hq' : q≤1) :
    v b < (u b q)^2 ∧ u b q*w b<(v b)^2 := by
  have hb0 : 0<b := by linarith
  have h1 : 0<6*b^2+4*b+1+8*q*(3*b+1)+16*q^2 := by positivity
  have h2 : 0<6*b^2+4*b-1+4*(1-q)*(b+1) := by
    nlinarith [mul_nonneg (show 0≤1-q by linarith) (show 0≤b+1 by linarith)]
  have h3 : 0<b^2*(6*b^2+4*b-1+4*(1-q)*(b+1)) := mul_pos (sq_pos_of_pos hb0) h2
  constructor
  · exact sub_pos.mp ((main_cubic_first_det b q).symm ▸ h1)
  · exact sub_pos.mp ((main_cubic_second_det b q).symm ▸ h3)

theorem main_cubic_lc {b q : ℝ} (hb : 1≤b) (hq : 0≤q) (hq' : q≤1) :
    StrictInteriorLC (cubic (u b q) (v b) (w b)) 2 :=
  (cubic_lc_iff ..).2 (main_cubic_determinants hb hq hq')

theorem C1_first_det (b : ℝ) : (3*b+4)^2-3*(b+1)^2=6*b^2+18*b+13 := by ring

theorem C1_second_det (b : ℝ) :
    (3*(b+1)^2)^2-(3*b+4)*((b+1)^2*b)=(b+1)^2*(6*b^2+14*b+9) := by ring

theorem C1_lc {b : ℝ} (hb : 1≤b) : StrictInteriorLC (C1 b) 2 := by
  have hb0 : 0<b := by linarith
  have h1 : 0<6*b^2+18*b+13 := by positivity
  have h2 : 0<(b+1)^2*(6*b^2+14*b+9) := by positivity
  apply (cubic_lc_iff ..).2
  exact ⟨sub_pos.mp ((C1_first_det b).symm ▸ h1),sub_pos.mp ((C1_second_det b).symm ▸ h2)⟩

theorem main_factor (b q : ℝ) :
    main b q = linear (b+1)*cubic (u b q) (v b) (w b) := by
  unfold main linear cubic u v w
  simp only [map_add,map_mul,map_pow,map_one,map_ofNat]
  ring

theorem linear_mul_cubic (a u v w : ℝ) :
    linear a*cubic u v w=quartic 1 (u+a) (v+a*u) (w+a*v) (a*w) := by
  unfold linear cubic quartic
  simp only [map_add,map_mul,map_one]
  ring

theorem quartic_lc_iff (r s t u v : ℝ) :
    StrictInteriorLC (quartic r s t u v) 3 ↔
      r*t<s^2 ∧ s*u<t^2 ∧ t*v<u^2 := by
  unfold StrictInteriorLC
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    exact ⟨by simpa [quartic,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_add] using h0,
      by simpa [quartic,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_add] using h1,
      by simpa [quartic,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_add] using h2⟩
  · rintro ⟨h0,h1,h2⟩ j hj
    interval_cases j <;> simp [quartic,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_add, h0, h1, h2]

theorem mul_linear_det_one (a u v : ℝ) :
    (u+a)^2-(v+a*u)=(u^2-v)+a*u+a^2 := by ring

theorem mul_linear_det_two (a u v w : ℝ) :
    (v+a*u)^2-(u+a)*(w+a*v)=(v^2-u*w)+a*(u*v-w)+a^2*(u^2-v) := by ring

theorem mul_linear_det_three (a u v w : ℝ) :
    (w+a*v)^2-(v+a*u)*(a*w)=w^2+a*v*w+a^2*(v^2-u*w) := by ring

theorem linear_mul_cubic_lc {a u v w : ℝ} (ha : 0<a) (hu : 0<u)
    (hv : 0<v) (hw : 0<w) (h1 : v<u^2) (h2 : u*w<v^2) :
    StrictInteriorLC (linear a*cubic u v w) 3 := by
  have h3 : w<u*v := by
    apply (mul_lt_mul_left hu).mp
    have hh := mul_lt_mul_of_pos_right h1 hv
    nlinarith only [h2,hh]
  have hdet1 : 0<(u^2-v)+a*u+a^2 := by
    exact add_pos_of_pos_of_nonneg (add_pos (sub_pos.mpr h1) (mul_pos ha hu)) (sq_nonneg a)
  have hdet2 : 0<(v^2-u*w)+a*(u*v-w)+a^2*(u^2-v) := by
    exact add_pos (add_pos (sub_pos.mpr h2) (mul_pos ha (sub_pos.mpr h3)))
      (mul_pos (sq_pos_of_pos ha) (sub_pos.mpr h1))
  have hdet3 : 0<w^2+a*v*w+a^2*(v^2-u*w) := by
    exact add_pos (add_pos (sq_pos_of_pos hw) (mul_pos (mul_pos ha hv) hw))
      (mul_pos (sq_pos_of_pos ha) (sub_pos.mpr h2))
  rw [linear_mul_cubic]
  apply (quartic_lc_iff ..).2
  exact ⟨by simpa using sub_pos.mp ((mul_linear_det_one a u v).symm ▸ hdet1),
    sub_pos.mp ((mul_linear_det_two a u v w).symm ▸ hdet2),
    sub_pos.mp ((mul_linear_det_three a u v w).symm ▸ hdet3)⟩

theorem main_quartic_lc {b q : ℝ} (hb : 1≤b) (hq : 0≤q) (hq' : q≤1) :
    StrictInteriorLC (main b q) 3 := by
  have hb0 : 0<b := by linarith
  obtain ⟨h1,h2⟩ := main_cubic_determinants hb hq hq'
  rw [main_factor]
  refine linear_mul_cubic_lc (by positivity) ?_ ?_ ?_ h1 h2
  · unfold u; positivity
  · unfold v; positivity
  · unfold w; positivity

theorem main_quartic_formula (b q : ℝ) :
    main b q = quartic 1 (4*b+2+4*q) (6*b^2+6*b+1+4*q*(b+1))
      (2*(b+1)*b*(2*b+1)) ((b+1)^2*b^2) := by
  rw [main_factor,linear_mul_cubic]
  unfold u v w
  congr 1 <;> ring

noncomputable def reversed (b q : ℝ) : Polynomial ℝ :=
  (X+C (b+1))^2*(X+C b)^2+C (4*q)*X^2*(X+C (b+1))

theorem reverse_formula (b q : ℝ) :
    reversed b q = quartic ((b+1)^2*b^2) (2*(b+1)*b*(2*b+1))
      (6*b^2+6*b+1+4*q*(b+1)) (4*b+2+4*q) 1 := by
  unfold reversed quartic
  simp only [map_add,map_mul,map_pow,map_one,map_ofNat]
  ring

theorem reverse_coeff (b q : ℝ) (j : ℕ) (hj : j≤4) :
    (reversed b q).coeff j = (main b q).coeff (4-j) := by
  rw [reverse_formula,main_quartic_formula]
  interval_cases j <;>
    simp only [quartic,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C,
      Nat.reduceSub,↓reduceIte,zero_add,add_zero] <;> norm_num

theorem reverse_quartic_lc {b q : ℝ} (hb : 1≤b) (hq : 0≤q) (hq' : q≤1) :
    StrictInteriorLC (reversed b q) 3 := by
  intro j hj
  have h := main_quartic_lc hb hq hq'
  interval_cases j
  · rw [reverse_coeff b q 0 (by decide),reverse_coeff b q (0+1) (by decide),
      reverse_coeff b q (0+2) (by decide),mul_comm]
    exact h 2 (by decide)
  · rw [reverse_coeff b q 1 (by decide),reverse_coeff b q (1+1) (by decide),
      reverse_coeff b q (1+2) (by decide),mul_comm]
    exact h 1 (by decide)
  · rw [reverse_coeff b q 2 (by decide),reverse_coeff b q (2+1) (by decide),
      reverse_coeff b q (2+2) (by decide),mul_comm]
    exact h 0 (by decide)

#print axioms cubic_lc_iff
#print axioms main_cubic_first_det
#print axioms main_cubic_second_det
#print axioms main_cubic_determinants
#print axioms main_cubic_lc
#print axioms C1_first_det
#print axioms C1_second_det
#print axioms C1_lc
#print axioms main_factor
#print axioms linear_mul_cubic
#print axioms quartic_lc_iff
#print axioms mul_linear_det_one
#print axioms mul_linear_det_two
#print axioms mul_linear_det_three
#print axioms linear_mul_cubic_lc
#print axioms main_quartic_lc
#print axioms main_quartic_formula
#print axioms reverse_formula
#print axioms reverse_coeff
#print axioms reverse_quartic_lc
end GalvinSharpeBlocks
