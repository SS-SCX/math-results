import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

open scoped BigOperators

namespace RadialWedgeScalar
noncomputable section

def critical (c k : ℝ) : ℝ := Real.sqrt (4*c^2+k^2)-2*c
def indicial (c k β : ℝ) : ℝ := β^2+4*c*β-k^2

theorem critical_positive (c k : ℝ) (hc : 0 ≤ c) (hk : 0 < k) : 0 < critical c k := by
  apply sub_pos.mpr
  exact (Real.lt_sqrt (by positivity)).2 (by nlinarith only [sq_pos_of_pos hk])

theorem critical_equation (c k : ℝ) : (critical c k)^2 + 4*c*critical c k = k^2 := by
  have h := Real.sq_sqrt (show 0 ≤ 4*c^2+k^2 by positivity)
  unfold critical
  nlinarith only [h]

theorem indicial_factorization (c k β : ℝ) :
    indicial c k β = (β-critical c k)*(β+critical c k+4*c) := by
  unfold indicial
  linear_combination (critical_equation c k)

theorem indicial_above (c k β : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hβ : 0 ≤ β) :
    0 < indicial c k β ↔ critical c k < β := by
  have hq := critical_positive c k hc hk
  rw [indicial_factorization,mul_pos_iff_of_pos_right (show 0 < β+critical c k+4*c by linarith),sub_pos]

theorem indicial_below (c k β : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hβ : 0 ≤ β) :
    indicial c k β < 0 ↔ β < critical c k := by
  have hq := critical_positive c k hc hk
  rw [indicial_factorization]
  have hpos : 0 < β+critical c k+4*c := by linarith
  constructor
  · intro h
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hh) hpos.le)) h
  · intro h
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hpos

theorem critical_rationalized (c k : ℝ) (hc : 0 ≤ c) (hk : 0 < k) :
    critical c k = k^2/(Real.sqrt (4*c^2+k^2)+2*c) := by
  have hden : 0 < Real.sqrt (4*c^2+k^2)+2*c := by positivity
  apply (eq_div_iff hden.ne').2
  have h := Real.sq_sqrt (show 0 ≤ 4*c^2+k^2 by positivity)
  unfold critical
  nlinarith only [h]

theorem critical_below_twice (c k s : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hs : 0 < s)
    (h : (k^2-4*s^2)/(8*s) < c) : critical c k < 2*s := by
  apply (indicial_above c k (2*s) hc hk (by positivity)).mp
  have hh := (div_lt_iff₀ (show 0 < 8*s by positivity)).mp h
  unfold indicial
  nlinarith only [hh]

abbrev Point := ℝ × ℝ

/-- Euclidean square, not the default product norm. -/
def euclSq (x : Point) : ℝ := x.1^2+x.2^2
def denom (c : ℝ) (x : Point) : ℝ := euclSq x+4*c^2+1
def mu (c : ℝ) (x : Point) : Point := (c*x.1/denom c x,c*x.2/denom c x)

def step : Fin 4 → Point := ![(1,0),(-1,0),(0,1),(0,-1)]
def prob (c : ℝ) (x : Point) : Fin 4 → ℝ :=
  ![1/4+(mu c x).1/2,1/4-(mu c x).1/2,1/4+(mu c x).2/2,1/4-(mu c x).2/2]

theorem denom_pos (c : ℝ) (x : Point) : 0 < denom c x := by
  unfold denom euclSq
  positivity

theorem coord_abs_lt_quarter (c a b : ℝ) (hc : 0 ≤ c) :
    |c*a/(a^2+b^2+4*c^2+1)| < 1/4 := by
  have hden : 0 < a^2+b^2+4*c^2+1 := by positivity
  have hs : 4*c*|a| < a^2+b^2+4*c^2+1 := by
    nlinarith only [sq_nonneg (|a|-2*c), sq_abs a, sq_nonneg b]
  rw [abs_div,abs_of_pos hden,abs_mul,abs_of_nonneg hc]
  exact (div_lt_iff₀ hden).mpr (by linarith only [hs])

theorem mu_abs_bounds (c : ℝ) (x : Point) (hc : 0 ≤ c) :
    |(mu c x).1| < 1/4 ∧ |(mu c x).2| < 1/4 := by
  constructor
  · exact coord_abs_lt_quarter c x.1 x.2 hc
  · simpa only [mu,denom,euclSq,add_comm (x.2^2) (x.1^2)] using
      coord_abs_lt_quarter c x.2 x.1 hc

theorem prob_strict_elliptic (c : ℝ) (x : Point) (hc : 0 ≤ c) (i : Fin 4) :
    1/8 < prob c x i := by
  obtain ⟨hA,hB⟩ := mu_abs_bounds c x hc
  obtain ⟨hAl,hAu⟩ := abs_lt.mp hA
  obtain ⟨hBl,hBu⟩ := abs_lt.mp hB
  fin_cases i
  · change 1/8 < 1/4+(mu c x).1/2; linarith only [hAl]
  · change 1/8 < 1/4-(mu c x).1/2; linarith only [hAu]
  · change 1/8 < 1/4+(mu c x).2/2; linarith only [hBl]
  · change 1/8 < 1/4-(mu c x).2/2; linarith only [hBu]

theorem total_mass (c : ℝ) (x : Point) : ∑ i : Fin 4, prob c x i = 1 := by
  simp [Fin.sum_univ_succ, prob]
  ring

theorem mean_coordinates (c : ℝ) (x : Point) :
    (∑ i : Fin 4, prob c x i * (step i).1) = (mu c x).1 ∧
    (∑ i : Fin 4, prob c x i * (step i).2) = (mu c x).2 := by
  constructor <;> simp [Fin.sum_univ_succ,prob,step] <;> ring

theorem second_moments (c : ℝ) (x : Point) :
    (∑ i : Fin 4, prob c x i * (step i).1^2) = 1/2 ∧
    (∑ i : Fin 4, prob c x i * (step i).2^2) = 1/2 ∧
    (∑ i : Fin 4, prob c x i * (step i).1*(step i).2) = 0 := by
  refine ⟨?_,?_,?_⟩ <;> simp [Fin.sum_univ_succ,prob,step] <;> ring

theorem mean_square_increment (c : ℝ) (x : Point) :
    (∑ i : Fin 4, prob c x i * (euclSq (x+step i)-euclSq x)) =
      1+2*(c*euclSq x/denom c x) := by
  simp [Fin.sum_univ_succ,prob,step,euclSq,mu]
  ring

theorem squared_radial_drift_ge_one (c : ℝ) (x : Point) (hc : 0 ≤ c) :
    1 ≤ ∑ i : Fin 4, prob c x i * (euclSq (x+step i)-euclSq x) := by
  rw [mean_square_increment]
  have h := denom_pos c x
  unfold euclSq
  exact le_add_of_nonneg_right (by positivity)

theorem centered_trace_identity (c : ℝ) (x : Point) :
    (∑ i : Fin 4, prob c x i * euclSq (step i-mu c x)) =
      1-euclSq (mu c x) := by
  simp [Fin.sum_univ_succ,prob,step,euclSq]
  ring

theorem centered_trace_le_one (c : ℝ) (x : Point) :
    (∑ i : Fin 4, prob c x i * euclSq (step i-mu c x)) ≤ 1 := by
  rw [centered_trace_identity]
  unfold euclSq
  exact sub_le_self _ (by positivity)


theorem mean_vector (c : ℝ) (x : Point) :
    (∑ i : Fin 4, prob c x i • step i) = mu c x := by
  ext <;> simp [Fin.sum_univ_succ,prob,step] <;> ring

theorem mu_euclSq_exact (c : ℝ) (x : Point) :
    euclSq (mu c x) = (c/denom c x)^2 * euclSq x := by
  unfold mu euclSq
  dsimp
  ring

theorem mu_euclSq_decay_bound (c : ℝ) (x : Point) (hx : 0 < euclSq x) :
    euclSq (mu c x) ≤ c^2/euclSq x := by
  have hden := denom_pos c x
  have hR : euclSq x ≤ denom c x := by
    unfold denom
    linarith only [sq_nonneg c]
  have hh : euclSq x/denom c x ≤ 1 := (div_le_iff₀ hden).mpr (by simpa using hR)
  have hn : 0 ≤ euclSq x/denom c x := div_nonneg hx.le hden.le
  apply (le_div_iff₀ hx).mpr
  rw [mu_euclSq_exact]
  calc
    _ = c^2*(euclSq x/denom c x)^2 := by ring
    _ ≤ c^2*(1:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hh 2) (sq_nonneg c)
    _ = c^2 := by ring

#print axioms mean_vector
#print axioms mu_euclSq_exact
#print axioms mu_euclSq_decay_bound

#print axioms critical_positive
#print axioms critical_equation
#print axioms indicial_factorization
#print axioms indicial_above
#print axioms indicial_below
#print axioms critical_rationalized
#print axioms critical_below_twice
#print axioms denom_pos
#print axioms coord_abs_lt_quarter
#print axioms mu_abs_bounds
#print axioms prob_strict_elliptic
#print axioms total_mass
#print axioms mean_coordinates
#print axioms second_moments
#print axioms mean_square_increment
#print axioms squared_radial_drift_ge_one
#print axioms centered_trace_identity
#print axioms centered_trace_le_one

end
end RadialWedgeScalar
