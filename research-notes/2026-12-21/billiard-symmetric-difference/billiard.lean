import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

open scoped BigOperators

namespace SymmetricDifferenceScalar
noncomputable section

abbrev Point := ℝ × ℝ

def bracket (A B : Point) : ℝ := A.1*B.2-A.2*B.1

def P (A B : Point) : Point := (3/2 : ℝ) • A - (1/2 : ℝ) • B
def Q (A B : Point) : Point := (3/2 : ℝ) • B - (1/2 : ℝ) • A

theorem endpoint_P (A B : Point) : P A B = (1/2 : ℝ) • ((3:ℝ) • A - B) := by
  ext <;> simp [P] <;> ring

theorem endpoint_Q (A B : Point) : Q A B = (1/2 : ℝ) • ((3:ℝ) • B - A) := by
  ext <;> simp [Q] <;> ring

theorem quarter_A (A B : Point) : A = (3/4 : ℝ) • P A B + (1/4 : ℝ) • Q A B := by
  ext <;> simp [P,Q] <;> ring

theorem quarter_B (A B : Point) : B = (1/4 : ℝ) • P A B + (3/4 : ℝ) • Q A B := by
  ext <;> simp [P,Q] <;> ring

theorem quarter_pieces (A B : Point) :
    A-P A B = (1/4 : ℝ) • (Q A B-P A B) ∧
      Q A B-B = (1/4 : ℝ) • (Q A B-P A B) ∧
      B-A = (1/2 : ℝ) • (Q A B-P A B) := by
  refine ⟨?_,?_,?_⟩ <;> ext <;> simp [P,Q] <;> ring

theorem area_bracket (A B : Point) : bracket (P A B) (Q A B) = 2*bracket A B := by
  simp [bracket,P,Q]
  ring

theorem liouville_bilinear (A B A' B' : Point) :
    bracket (Q A B) (Q A' B')-bracket (P A B) (P A' B') =
      2*(bracket B B'-bracket A A') := by
  simp [bracket,P,Q]
  ring

theorem P_curve_derivative (A B : ℝ → Point) (t : ℝ) (A' B' : Point)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => P (A s) (B s)) (P A' B') t :=
  (hA.const_smul (3/2 : ℝ)).sub (hB.const_smul (1/2 : ℝ))

theorem Q_curve_derivative (A B : ℝ → Point) (t : ℝ) (A' B' : Point)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => Q (A s) (B s)) (Q A' B') t :=
  (hB.const_smul (3/2 : ℝ)).sub (hA.const_smul (1/2 : ℝ))

theorem liouville_curve_derivatives (A B : ℝ → Point) (t : ℝ) (A' B' : Point)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    bracket (Q (A t) (B t)) (deriv (fun s => Q (A s) (B s)) t) -
      bracket (P (A t) (B t)) (deriv (fun s => P (A s) (B s)) t) =
      2*(bracket (B t) B'-bracket (A t) A') := by
  rw [(P_curve_derivative A B t A' B' hA hB).deriv,
    (Q_curve_derivative A B t A' B' hA hB).deriv]
  exact liouville_bilinear _ _ _ _

theorem jacobian_bilinear (A' B' : Point) :
    bracket ((3/2 : ℝ) • A') ((-1/2 : ℝ) • B') = (-3/4)*bracket A' B' ∧
    bracket ((-1/2 : ℝ) • A') ((3/2 : ℝ) • B') = (-3/4)*bracket A' B' := by
  constructor <;> simp [bracket] <;> ring

theorem P_partials (A B : ℝ → Point) (s t : ℝ) (A' B' : Point)
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' t) :
    deriv (fun u => P (A u) (B t)) s = (3/2 : ℝ) • A' ∧
    deriv (fun v => P (A s) (B v)) t = (-1/2 : ℝ) • B' := by
  constructor
  · exact ((hA.const_smul (3/2 : ℝ)).sub_const ((1/2 : ℝ) • B t)).deriv
  · simpa only [P, neg_div, neg_smul] using
      (((hB.const_smul (1/2 : ℝ)).const_sub ((3/2 : ℝ) • A s))).deriv

theorem Q_partials (A B : ℝ → Point) (s t : ℝ) (A' B' : Point)
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' t) :
    deriv (fun u => Q (A u) (B t)) s = (-1/2 : ℝ) • A' ∧
    deriv (fun v => Q (A s) (B v)) t = (3/2 : ℝ) • B' := by
  constructor
  · simpa only [Q, neg_div, neg_smul] using
      (((hA.const_smul (1/2 : ℝ)).const_sub ((3/2 : ℝ) • B t))).deriv
  · exact ((hB.const_smul (3/2 : ℝ)).sub_const ((1/2 : ℝ) • A s)).deriv

theorem actual_partial_jacobians (A B : ℝ → Point) (s t : ℝ) (A' B' : Point)
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' t) :
    bracket (deriv (fun u => P (A u) (B t)) s) (deriv (fun v => P (A s) (B v)) t)
      = (-3/4)*bracket A' B' ∧
    bracket (deriv (fun u => Q (A u) (B t)) s) (deriv (fun v => Q (A s) (B v)) t)
      = (-3/4)*bracket A' B' := by
  obtain ⟨h1,h2⟩ := P_partials A B s t A' B' hA hB
  obtain ⟨h3,h4⟩ := Q_partials A B s t A' B' hA hB
  rw [h1,h2,h3,h4]
  exact jacobian_bilinear A' B'

theorem finite_edge_cap_action {ι : Type*} (T : Finset ι) (A B : ι → Point)
    (arc cap : ι → ℝ) (whole winding : ℝ)
    (hc : ∀ i ∈ T, cap i = arc i - bracket (A i) (B i)/2)
    (hw : ∑ i ∈ T, arc i = winding*whole) :
    (∑ i ∈ T, bracket (P (A i) (B i)) (Q (A i) (B i))/2) =
      2*winding*whole - 2*(∑ i ∈ T, cap i) := by
  calc
    _ = ∑ i ∈ T, (2*arc i - 2*cap i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [area_bracket]
      linarith only [hc i hi]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
      ring

theorem finite_cycle_cap_action {ι : Type*} (T : Finset ι) (v A B : ι → Point)
    (next : ι → ι) (arc cap : ι → ℝ) (whole winding : ℝ)
    (hP : ∀ i ∈ T, v i = P (A i) (B i))
    (hQ : ∀ i ∈ T, v (next i) = Q (A i) (B i))
    (hc : ∀ i ∈ T, cap i = arc i - bracket (A i) (B i)/2)
    (hw : ∑ i ∈ T, arc i = winding*whole) :
    (∑ i ∈ T, bracket (v i) (v (next i))/2) =
      2*winding*whole - 2*(∑ i ∈ T, cap i) := by
  calc
    _ = ∑ i ∈ T, bracket (P (A i) (B i)) (Q (A i) (B i))/2 := by
      exact Finset.sum_congr rfl (fun i hi => by rw [hP i hi,hQ i hi])
    _ = _ := finite_edge_cap_action T A B arc cap whole winding hc hw

#print axioms endpoint_P
#print axioms endpoint_Q
#print axioms quarter_A
#print axioms quarter_B
#print axioms quarter_pieces
#print axioms area_bracket
#print axioms liouville_bilinear
#print axioms P_curve_derivative
#print axioms Q_curve_derivative
#print axioms liouville_curve_derivatives
#print axioms jacobian_bilinear
#print axioms P_partials
#print axioms Q_partials
#print axioms actual_partial_jacobians
#print axioms finite_edge_cap_action
#print axioms finite_cycle_cap_action

end
end SymmetricDifferenceScalar
