import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic
open Matrix
namespace GaussianMixtureCertificate

section Ring
variable {K : Type*} [CommRing K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
def D (A : M₂) := A.det
def T (t₁ t₂ : K) : M₂ := Matrix.diagonal ![t₁,t₂]
def B (A X Y : M₂) (t₁ t₂ : K) : M₂ :=
  T t₁ t₂ * X.transpose * A.adjugate * Y
def R (A X Y : M₂) (t₁ t₂ : K) : M₂ :=
  D A ^ 3 • (1 : M₂) - B A X Y t₁ t₂
def C (A X Y : M₂) (t₁ t₂ : K) : K :=
  D A ^ 5 - D A ^ 2 * (B A X Y t₁ t₂).trace
    + t₁*t₂*X.det*Y.det

theorem det_scalar_sub (s : K) (Q : M₂) :
    (s • (1 : M₂) - Q).det = s^2 - s*Q.trace+Q.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
  ring

theorem det_diag_two (t₁ t₂ : K) : (T t₁ t₂).det=t₁*t₂ := by
  simp [T, Matrix.det_fin_two, Matrix.diagonal_apply]

theorem det_adjugate_two (A : M₂) : A.adjugate.det=A.det := by
  simp [Matrix.det_adjugate]

theorem det_block_factor (A X Y : M₂) (t₁ t₂ : K) :
    (B A X Y t₁ t₂).det = D A * (t₁*t₂*X.det*Y.det) := by
  simp only [B, Matrix.det_mul, Matrix.det_transpose,
    det_diag_two, det_adjugate_two, D]
  ring

theorem det_R_factor (A X Y : M₂) (t₁ t₂ : K) :
    (R A X Y t₁ t₂).det = D A * C A X Y t₁ t₂ := by
  rw [R, det_scalar_sub, det_block_factor, C]
  ring

theorem reduced_zero_iff (A X Y : M₂) (t₁ t₂ : K) [IsDomain K]
    (h : D A≠0) :
    (R A X Y t₁ t₂).det=0 ↔ C A X Y t₁ t₂=0 := by
  rw [det_R_factor, mul_eq_zero]
  simp [h]

end Ring

section PolynomialChart

open Polynomial
variable {K : Type*} [CommRing K]

/-- Restriction of the second equation to the infinity chart, once the radial
correction annihilates the radial vector. -/
theorem chart_radial_row (A X Y : Matrix (Fin 2) (Fin 2) K) (t₁ t₂ u : K)
    (hb : (B A X Y t₁ t₂).mulVec ![1,u] 1 = 0) :
    R A X Y t₁ t₂ 1 0 + u * R A X Y t₁ t₂ 1 1 = u * D A^3 := by
  have hb' : B A X Y t₁ t₂ 1 0 + B A X Y t₁ t₂ 1 1 * u = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb
  simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp
  linear_combination -hb'

/-- Derivative numerator of the second equation, restricted to the affine chart. -/
noncomputable def Q (p r₁ r₂ : K[X]) : K[X] :=
  p.derivative * (r₂ + Polynomial.X*r₁) - 10*p*r₁

theorem chart_q_factor (d h p r₁ r₂ : K[X]) (hp : p=d^2*h)
    (hr : r₂+Polynomial.X*r₁=Polynomial.X*d^3) :
    Q p r₁ r₂ = d^2*(p.derivative*Polynomial.X*d-10*h*r₁) := by
  rw [Q,hr]
  nth_rw 2 [hp]
  ring

theorem chart_square_divides (d h p r₁ r₂ : K[X]) (hp : p=d^2*h)
    (hr : r₂+Polynomial.X*r₁=Polynomial.X*d^3) :
    d^2 ∣ Q p r₁ r₂ :=
  ⟨p.derivative*Polynomial.X*d-10*h*r₁, chart_q_factor d h p r₁ r₂ hp hr⟩

theorem chart_root_value_deriv_zero (d h p r₁ r₂ : K[X]) (hp : p=d^2*h)
    (hr : r₂+Polynomial.X*r₁=Polynomial.X*d^3) (u : K) (hu : d.eval u=0) :
    (Q p r₁ r₂).eval u=0 ∧ (Q p r₁ r₂).derivative.eval u=0 := by
  rw [chart_q_factor d h p r₁ r₂ hp hr, pow_two, Polynomial.derivative_mul,
    Polynomial.derivative_mul]
  simp [hu]

theorem chart_root_factor_sq (d h p r₁ r₂ : K[X]) (hp : p=d^2*h)
    (hr : r₂+Polynomial.X*r₁=Polynomial.X*d^3) (u : K) (hu : d.eval u=0) :
    (Polynomial.X-Polynomial.C u)^2 ∣ Q p r₁ r₂ := by
  obtain ⟨e,he⟩ := Polynomial.dvd_iff_isRoot.mpr (show d.IsRoot u from hu)
  apply dvd_trans _ (chart_square_divides d h p r₁ r₂ hp hr)
  rw [he,mul_pow]
  exact dvd_mul_right _ _

theorem chart_root_multiplicity (d h p r₁ r₂ : K[X]) [DecidableEq K]
    (hp : p=d^2*h) (hr : r₂+Polynomial.X*r₁=Polynomial.X*d^3)
    (u : K) (hu : d.eval u=0) (hn : Q p r₁ r₂ ≠ 0) :
    2 ≤ (Q p r₁ r₂).rootMultiplicity u := by
  exact (Polynomial.le_rootMultiplicity_iff hn).mpr (chart_root_factor_sq d h p r₁ r₂ hp hr u hu)

theorem radial_block_annihilation (A X Y : Matrix (Fin 2) (Fin 2) K)
    (t₁ t₂ : K) (v : Fin 2 → K) (h : Y.mulVec v=0) :
    (B A X Y t₁ t₂).mulVec v=0 := by
  rw [B, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem actual_chart_root_multiplicity [DecidableEq K]
    (A U V : Matrix (Fin 2) (Fin 2) K[X]) (t₁ t₂ h : K[X])
    (hv : V.mulVec ![1,Polynomial.X]=0) (u : K) (hu : (D A).eval u=0)
    (hn : Q ((D A)^2*h) (R A U V t₁ t₂ 1 1) (R A U V t₁ t₂ 1 0)≠0) :
    2 ≤ (Q ((D A)^2*h) (R A U V t₁ t₂ 1 1)
      (R A U V t₁ t₂ 1 0)).rootMultiplicity u := by
  have hb := radial_block_annihilation A U V t₁ t₂ ![1,Polynomial.X] hv
  exact chart_root_multiplicity (D A) h _ _ _ rfl
    (chart_radial_row A U V t₁ t₂ Polynomial.X (congrFun hb 1)) u hu hn

end PolynomialChart

end GaussianMixtureCertificate
#print axioms GaussianMixtureCertificate.det_scalar_sub
#print axioms GaussianMixtureCertificate.det_diag_two
#print axioms GaussianMixtureCertificate.det_adjugate_two
#print axioms GaussianMixtureCertificate.det_block_factor
#print axioms GaussianMixtureCertificate.det_R_factor
#print axioms GaussianMixtureCertificate.reduced_zero_iff
#print axioms GaussianMixtureCertificate.chart_radial_row
#print axioms GaussianMixtureCertificate.chart_q_factor
#print axioms GaussianMixtureCertificate.chart_square_divides
#print axioms GaussianMixtureCertificate.chart_root_value_deriv_zero
#print axioms GaussianMixtureCertificate.chart_root_factor_sq
#print axioms GaussianMixtureCertificate.chart_root_multiplicity
#print axioms GaussianMixtureCertificate.radial_block_annihilation
#print axioms GaussianMixtureCertificate.actual_chart_root_multiplicity
