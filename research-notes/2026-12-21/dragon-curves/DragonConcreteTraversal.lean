import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DragonConcrete

abbrev ZPoly := List Int
def pAdd : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::pAdd p q
def pScale (k : Int) (p : ZPoly) := p.map (k*·)
def pNeg := pScale (-1)
def pSub (p q : ZPoly) := pAdd p (pNeg q)
def pMul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | _, [] => []
  | [a], q => pScale a q
  | a::b::p, q => pAdd (pScale a q) (0 :: pMul (b::p) q)
def pPow (p : ZPoly) : Nat → ZPoly
  | 0 => [1]
  | n+1 => pMul p (pPow p n)
abbrev CPoly := ZPoly × ZPoly
def cAdd (p q : CPoly) : CPoly := (pAdd p.1 q.1, pAdd p.2 q.2)
def cScale (k : Int) (p : CPoly) : CPoly := (pScale k p.1, pScale k p.2)
def cSub (p q : CPoly) : CPoly := cAdd p (cScale (-1) q)
def cMul (p q : CPoly) : CPoly := (pSub (pMul p.1 q.1) (pMul p.2 q.2), pAdd (pMul p.1 q.2) (pMul p.2 q.1))
def cDet (p q : CPoly) : ZPoly := pSub (pMul p.1 q.2) (pMul p.2 q.1)
def cNorm (p : CPoly) : ZPoly := pAdd (pMul p.1 p.1) (pMul p.2 p.2)
structure Map where
  m : CPoly
  c : CPoly
  d : Nat

def compose (M : Int) (p q : Map) : Map :=
  let A := pPow [M,M] q.d
  ⟨cMul p.m q.m, cAdd (cScale (2 ^ q.d) (pMul A p.c.1,pMul A p.c.2)) (cMul p.m q.c), p.d + q.d⟩

def ze : CPoly := ([],[])
def aa (M : Int) : ZPoly := [M,M]
def ww (L U : Int) : ZPoly := [L,U]
def mpF (L U M : Int) : Map := ⟨(aa M,ww L U),ze,1⟩
def mpG (L U M : Int) : Map := ⟨(pNeg (aa M),ww L U),(pScale 2 (aa M),[]),1⟩
def mpT (L U M : Int) : Map := ⟨(pNeg (pAdd (pMul (aa M) (aa M)) (pMul (ww L U) (ww L U))),[]),ze,2⟩
def mpU (L U M : Int) : Map := cMul ((aa M),pNeg (ww L U)) ((aa M),pNeg (ww L U)) |> fun N => ⟨N,ze,2⟩

def pp (d : Nat) (p : ZPoly) : Bool :=
  (p.length == d+1) && p.all (fun c => decide (0 < c))

def diskPoly (D : ZPoly) (p q : Map) : ZPoly :=
  let J := cAdd (cScale 2 (cSub p.c q.c)) (cSub p.m q.m)
  pSub (pScale 10000 (cNorm J)) (pScale 169744 (pPow D p.d))

def segmentPos (d : Nat) (p q : Map) (sgn : Int) : Bool :=
  pp (2*d) (pScale sgn (cDet p.m (cSub q.c p.c))) &&
  pp (2*d) (pScale sgn (cDet p.m (cSub (cAdd q.c q.m) p.c)))

def witness (D : ZPoly) (p q : Map) (c : Char) : Bool :=
  if p.d != q.d then false else
  match c with
  | '0' => pp (2*p.d) (diskPoly D p q)
  | '1' => segmentPos p.d p q 1
  | '2' => segmentPos p.d p q (-1)
  | '3' => segmentPos p.d q p 1
  | '4' => segmentPos p.d q p (-1)
  | _ => false

def visit (M : Int) (D : ZPoly) (f g : Map) : Nat → Map → Map → List Char → Option (List Char)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | k+1, p, q, c::rest =>
    if witness D p q c then
      if c == '0' then some rest else do
        let pf := compose M p f
        let pg := compose M p g
        let qf := compose M q f
        let qg := compose M q g
        let a ← visit M D f g k pf qf rest
        let b ← visit M D f g k pf qg a
        let c ← visit M D f g k pg qf b
        visit M D f g k pg qg c
    else none

def check (L U M : Int) (r : Nat) (txt : String) : Bool :=
  let f := mpF L U M
  let g := mpG L U M
  let t := mpT L U M
  let u := mpU L U M
  let D := pAdd (pMul (aa M) (aa M)) (pMul (ww L U) (ww L U))
  let (p,q) := match r with
    | 0 => (compose M f f,compose M g f)
    | 1 => (compose M f f,compose M g g)
    | 2 => (compose M f g,compose M g f)
    | 3 => (compose M t f,compose M u g)
    | 4 => (compose M t g,compose M u f)
    | _ => (compose M t g,compose M u g)
  visit M D f g 18 p q txt.toList == some []

end DragonConcrete


namespace DragonGeometryBridge

noncomputable def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

noncomputable def directedSegment (c v : ℂ) : Set ℂ :=
  (fun t : ℝ => c + (t : ℂ) * v) '' Set.Icc 0 1

theorem cross_same_segment (c v : ℂ) (t : ℝ) :
    cross v (c + (t : ℂ) * v - c) = 0 := by
  simp [cross, Complex.mul_re, Complex.mul_im]
  ring

theorem cross_segment_linear (c v b w : ℂ) (t : ℝ) :
    cross v (b + (t : ℂ) * w - c) =
      (1 - t) * cross v (b - c) + t * cross v (b + w - c) := by
  simp [cross, Complex.mul_re, Complex.mul_im]
  ring

theorem strict_interp (p q t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hp : 0 < p) (hq : 0 < q) : 0 < (1 - t) * p + t * q := by
  rcases ht.1.eq_or_lt with he | hh
  · simpa [← he] using hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos hh hq)

theorem segment_separated (c v b w : ℂ)
    (h : (0 < cross v (b - c) ∧ 0 < cross v (b + w - c)) ∨
         (cross v (b - c) < 0 ∧ cross v (b + w - c) < 0)) :
    Disjoint (directedSegment c v) (directedSegment b w) := by
  refine Set.disjoint_left.2 ?_
  intro z hz hw
  obtain ⟨s, _, hs⟩ := hz
  obtain ⟨t, ht, ht'⟩ := hw
  have he := congrArg (fun x : ℂ => cross v (x - c)) (hs.trans ht'.symm)
  change cross v (c + (s : ℂ) * v - c) = cross v (b + (t : ℂ) * w - c) at he
  rw [cross_same_segment, cross_segment_linear] at he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (strict_interp _ _ t ht h1 h2).ne he
  · have hh := strict_interp _ _ t ht (neg_pos.mpr h1) (neg_pos.mpr h2)
    rw [mul_neg, mul_neg, ← neg_add, ← he, neg_zero] at hh
    exact lt_irrefl _ hh

noncomputable def disk (R : ℝ) : Set ℂ := {z | ‖z - (1 / 2 : ℂ)‖ ≤ R}

noncomputable def scaledImage (R s : ℝ) (M C : ℂ) : Set ℂ :=
  (fun z => (M * z + C) / (s : ℂ)) '' disk R

theorem disk_separated (R ρ s : ℝ) (M N C D : ℂ) (hρ : 0 ≤ ρ)
    (hs : s ≠ 0) (hM : ‖M‖ ≤ ρ) (hN : ‖N‖ ≤ ρ)
    (hGap : 16 * R ^ 2 * ρ ^ 2 < Complex.normSq (2 * (C - D) + M - N)) :
    Disjoint (scaledImage R s M C) (scaledImage R s N D) := by
  refine Set.disjoint_left.2 ?_
  intro x hx hy
  obtain ⟨z, hz, hz'⟩ := hx
  obtain ⟨w, hw, hw'⟩ := hy
  change ‖z - (1 / 2 : ℂ)‖ ≤ R at hz
  change ‖w - (1 / 2 : ℂ)‖ ≤ R at hw
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have he := congrArg (fun u : ℂ => u * (s : ℂ)) (hz'.trans hw'.symm)
  change ((M * z + C) / (s : ℂ)) * (s : ℂ) = ((N * w + D) / (s : ℂ)) * (s : ℂ) at he
  simp only [div_mul_cancel₀ _ hsc] at he
  have hJ : 2 * (C - D) + M - N = 2 * (N * (w - 1 / 2) - M * (z - 1 / 2)) := by
    linear_combination 2 * he
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hB : ‖2 * (C - D) + M - N‖ ≤ 4 * R * ρ := calc
    _ ≤ 2 * (‖N * (w - 1 / 2)‖ + ‖M * (z - 1 / 2)‖) := by
      rw [hJ, norm_mul, h2]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 2 * (ρ * R + ρ * R) := by
      rw [norm_mul, norm_mul]
      gcongr
    _ = _ := by ring
  have hSq := pow_le_pow_left₀ (norm_nonneg (2 * (C - D) + M - N)) hB 2
  rw [Complex.sq_norm] at hSq
  nlinarith

theorem disk_separated_integral_sign (A B : ℝ) (d : ℕ) (w : ℝ) (M N C D : ℂ)
    (hB : 0 < B)
    (hM : Complex.normSq M = (1 + w ^ 2) ^ d) (hN : Complex.normSq N = (1 + w ^ 2) ^ d)
    (hGap : 0 < B ^ 2 * Complex.normSq (2 * (C - D) + M - N)
      - 16 * A ^ 2 * (1 + w ^ 2) ^ d) :
    Disjoint (scaledImage (A / B) (2 ^ d) M C) (scaledImage (A / B) (2 ^ d) N D) := by
  have hNorm : ‖N‖ = ‖M‖ := by
    rw [Complex.norm_def, Complex.norm_def, hM, hN]
  refine disk_separated _ ‖M‖ _ _ _ _ _ (norm_nonneg M)
    (pow_ne_zero _ (by norm_num)) le_rfl hNorm.le ?_
  rw [Complex.sq_norm, hM, div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
  exact (div_lt_iff₀ (pow_pos hB _)).2 (by nlinarith)

section Tree

variable {α : Type*}

def stage (f g : α → α) (S : Set α) : ℕ → Set α
  | 0 => S
  | n + 1 => f '' stage f g S n ∪ g '' stage f g S n

inductive Cert (f g : α → α) (S K : Set α) : (α → α) → (α → α) → Prop
  | leaf (P Q) : Disjoint (P '' K) (Q '' K) → Cert f g S K P Q
  | branch (P Q) : Disjoint (P '' S) (Q '' S) →
      Cert f g S K (P ∘ f) (Q ∘ f) →
      Cert f g S K (P ∘ f) (Q ∘ g) →
      Cert f g S K (P ∘ g) (Q ∘ f) →
      Cert f g S K (P ∘ g) (Q ∘ g) →
      Cert f g S K P Q

theorem certificate_all_stages (f g : α → α) (S K : Set α) (P Q : α → α)
    (hK : ∀ n, stage f g S n ⊆ K) (hCert : Cert f g S K P Q) :
    ∀ n, Disjoint (P '' stage f g S n) (Q '' stage f g S n) := by
  induction hCert with
  | leaf P Q h =>
    intro n
    exact h.mono (Set.image_subset P (hK n)) (Set.image_subset Q (hK n))
  | branch P Q hS _ _ _ _ hff hfg hgf hgg =>
    intro n
    cases n with
    | zero => exact hS
    | succ n =>
      simp only [stage, Set.image_union, Set.image_image, Set.disjoint_union_left, Set.disjoint_union_right]
      exact ⟨⟨hff n, hgf n⟩, ⟨hfg n, hgg n⟩⟩

end Tree

end DragonGeometryBridge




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
namespace DragonConcrete

def pe (x : ℝ) : ZPoly → ℝ
  | [] => 0
  | a::p => a + x * pe x p

@[simp] theorem pe_add (x : ℝ) (p q : ZPoly) : pe x (pAdd p q) = pe x p + pe x q := by
  induction p generalizing q with
  | nil => cases q <;> simp [pAdd, pe]
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd, pe]
    | cons b q => simp [pAdd, pe, ih]; ring

@[simp] theorem pe_scale (x : ℝ) (k : Int) (p : ZPoly) :
    pe x (pScale k p) = (k : ℝ) * pe x p := by
  induction p with
  | nil => simp [pScale, pe]
  | cons a p ih =>
    change pe x (k*a :: pScale k p) = _ 
    simp [pe, ih]
    ring

@[simp] theorem pe_neg (x : ℝ) (p : ZPoly) : pe x (pNeg p) = -pe x p := by simp [pNeg]

@[simp] theorem pe_sub (x : ℝ) (p q : ZPoly) : pe x (pSub p q) = pe x p - pe x q := by simp [pSub, sub_eq_add_neg]

@[simp] theorem pe_mul (x : ℝ) (p q : ZPoly) : pe x (pMul p q) = pe x p * pe x q := by
  induction p with
  | nil => simp [pMul, pe]
  | cons a p ih =>
    cases q with
    | nil => simp [pMul, pe]
    | cons b q =>
      cases p with
      | nil => simp [pMul, pe]
      | cons c p =>
        have e : pe x (pMul (a::c::p) (b::q)) =
           pe x (pScale a (b::q)) + pe x (0 :: pMul (c::p) (b::q)) := by
          rw [pMul, pe_add]; simp
        rw [e, pe_scale]
        simp [pe, ih]
        ring

@[simp] theorem pe_pow (x : ℝ) (p : ZPoly) (d : Nat) :
    pe x (pPow p d) = pe x p ^ d := by
  induction d with
  | zero => simp [pPow, pe]
  | succ d ih => rw [pPow, pe_mul, ih, pow_succ']

lemma pe_nonneg_of_nonneg (x : ℝ) (hx : 0 ≤ x) (p : ZPoly)
    (hp : ∀ z ∈ p, 0 ≤ z) : 0 ≤ pe x p := by
  induction p with
  | nil => simp [pe]
  | cons z p ih =>
    have hz : (0 : ℝ) ≤ z := by exact_mod_cast hp z (by simp)
    have hrest : ∀ w ∈ p, 0 ≤ w := fun w hw => hp w (by simp [hw])
    apply add_nonneg hz (mul_nonneg hx (ih hrest))

theorem pe_pos_of_check (x : ℝ) (hx : 0 ≤ x) {p : ZPoly} {d : Nat} (hp : pp d p = true) :
    0 < pe x p := by
  have hlen : p.length = d+1 := by simpa [pp] using (Bool.and_eq_true_iff.mp hp).1
  have hAll : ∀ z ∈ p, 0 < z := by
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2
    exact fun z hz => of_decide_eq_true (hh z hz)
  cases p with
  | nil => simp at hlen
  | cons z p =>
    have hz : (0 : ℝ) < z := by exact_mod_cast hAll z (by simp)
    have hr : ∀ w ∈ p, 0 ≤ w := fun w hw => (hAll w (by simp [hw])).le
    exact add_pos_of_pos_of_nonneg hz (mul_nonneg hx (pe_nonneg_of_nonneg x hx p hr))

def ce (x : ℝ) (p : CPoly) : ℂ := ⟨pe x p.1,pe x p.2⟩
@[simp] theorem ce_re (x : ℝ) (p : CPoly) : (ce x p).re = pe x p.1 := rfl
@[simp] theorem ce_im (x : ℝ) (p : CPoly) : (ce x p).im = pe x p.2 := rfl

@[simp] theorem ce_add (x : ℝ) (p q : CPoly) : ce x (cAdd p q) = ce x p + ce x q := by
  apply Complex.ext <;> simp [cAdd]
@[simp] theorem ce_scale (x : ℝ) (k : Int) (p : CPoly) :
    ce x (cScale k p) = ((k : ℝ) : ℂ) * ce x p := by
  apply Complex.ext <;> simp [cScale, Complex.mul_re, Complex.mul_im]
@[simp] theorem ce_sub (x : ℝ) (p q : CPoly) : ce x (cSub p q) = ce x p - ce x q := by
  simp [cSub, sub_eq_add_neg]
@[simp] theorem ce_mul (x : ℝ) (p q : CPoly) : ce x (cMul p q) = ce x p * ce x q := by
  apply Complex.ext <;> simp [cMul, Complex.mul_re, Complex.mul_im]
@[simp] theorem ce_zero (x : ℝ) : ce x ze = 0 := by
  apply Complex.ext <;> simp [ze, pe]

end DragonConcrete
namespace DragonConcrete

def coordinate (x : ℝ) (M : Int) : ℝ := pe x (aa M)
def denominator (x : ℝ) (M : Int) (d : Nat) : ℝ := (2 * coordinate x M) ^ d
noncomputable def fn (x : ℝ) (M : Int) (p : Map) (z : ℂ) : ℂ :=
  (ce x p.m * z + ce x p.c) / (denominator x M p.d : ℂ)
def good (x : ℝ) (D : ZPoly) (p : Map) : Prop :=
  Complex.normSq (ce x p.m) = pe x D ^ p.d

@[simp] theorem coord_eq (x : ℝ) (M : Int) :
    coordinate x M = M * (1 + x) := by simp [coordinate, aa, pe]; ring

theorem coord_pos (x : ℝ) (M : Int) (hx : 0 ≤ x) (hM : 0 < M) :
    0 < coordinate x M := by
  rw [coord_eq]
  have H : 0 < (M : ℝ) := by exact_mod_cast hM
  exact mul_pos H (by linarith)

theorem den_pos {x : ℝ} {M : Int} (hx : 0 ≤ x) (hM : 0 < M) (d : Nat) :
    0 < denominator x M d :=
  pow_pos (mul_pos (by norm_num) (coord_pos x M hx hM)) d

theorem den_ne {x : ℝ} {M : Int} (hx : 0 ≤ x) (hM : 0 < M) (d : Nat) :
    (denominator x M d : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (den_pos hx hM d).ne'

theorem compose_c (x : ℝ) (M : Int) (p q : Map) :
    ce x (compose M p q).c = (denominator x M q.d : ℂ) * ce x p.c + ce x p.m * ce x q.c := by
  simp only [compose, ce_add, ce_scale, ce_mul]
  have h : ce x (pMul (pPow [M,M] q.d) p.c.1, pMul (pPow [M,M] q.d) p.c.2) =
      ((coordinate x M ^ q.d : ℝ) : ℂ) * ce x p.c := by
    apply Complex.ext <;> simp only [ce_re, ce_im, pe_mul, pe_pow, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add, coordinate, aa]
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, denominator, mul_pow]
  push_cast
  rfl

theorem fn_comp (x : ℝ) (M : Int) (hx : 0 ≤ x) (hM : 0 < M) (p q : Map) :
    fn x M (compose M p q) = fn x M p ∘ fn x M q := by
  ext z
  have he : denominator x M (p.d + q.d) = denominator x M p.d * denominator x M q.d := by
    simp [denominator, pow_add]
  change (ce x (cMul p.m q.m) * z + ce x (compose M p q).c) /
      (denominator x M (p.d + q.d) : ℂ) =
      (ce x p.m * ((ce x q.m * z + ce x q.c) / (denominator x M q.d : ℂ))
       + ce x p.c) / (denominator x M p.d : ℂ)
  rw [ce_mul, compose_c, he, Complex.ofReal_mul]
  field_simp [den_ne hx hM]
  ring

theorem good_comp (x : ℝ) (M : Int) (D : ZPoly) (p q : Map) (hp : good x D p) (hq : good x D q) :
    good x D (compose M p q) := by
  simpa [good, compose, Complex.normSq_mul, hp, hq, pow_add] using
    congrArg₂ (·*·) hp hq

def dpoly (L U M : Int) : ZPoly := pAdd (pMul (aa M) (aa M)) (pMul (ww L U) (ww L U))

theorem eD (x : ℝ) (L U M : Int) :
    pe x (dpoly L U M) = (coordinate x M)^2 + (pe x (ww L U))^2 := by
  simp [dpoly, coordinate, pow_two]

theorem good_F (x : ℝ) (L U M : Int) : good x (dpoly L U M) (mpF L U M) := by
  rw [good, eD, Complex.normSq_apply]
  simp [mpF, coordinate, pow_two]

theorem good_G (x : ℝ) (L U M : Int) : good x (dpoly L U M) (mpG L U M) := by
  rw [good, eD, Complex.normSq_apply]
  simp [mpG, coordinate, pow_two]

theorem good_T (x : ℝ) (L U M : Int) : good x (dpoly L U M) (mpT L U M) := by
  rw [good, eD, Complex.normSq_apply]
  simp [mpT, coordinate, pe, pow_two]
  ring

theorem good_U (x : ℝ) (L U M : Int) : good x (dpoly L U M) (mpU L U M) := by
  rw [good, eD]
  change Complex.normSq (ce x (cMul (aa M, pNeg (ww L U)) (aa M, pNeg (ww L U)))) = _
  rw [ce_mul, Complex.normSq_mul, Complex.normSq_apply]
  simp [coordinate, mpU, pow_two]

end DragonConcrete
namespace DragonConcrete
open DragonGeometryBridge

def S : Set ℂ := directedSegment 0 1
def K : Set ℂ := disk (103/100)

private theorem scale_image_disjoint (A B : Set ℂ) (s : ℂ) (hs : s ≠ 0)
    (h : Disjoint A B) : Disjoint ((fun z : ℂ => z/s) '' A) ((fun z : ℂ => z/s) '' B) := by
  refine Set.disjoint_left.2 ?_
  intro y hA hB
  obtain ⟨a, ha, e⟩ := hA
  obtain ⟨b, hb, e'⟩ := hB
  have he : a = b := (div_left_inj' hs).1 (e.trans e'.symm)
  exact Set.disjoint_left.mp h ha (he.symm ▸ hb)

private theorem fn_S_image (x : ℝ) (M : Int) (p : Map) :
    fn x M p '' S =
      (fun z : ℂ => z / (denominator x M p.d : ℂ)) '' directedSegment (ce x p.c) (ce x p.m) := by
  rw [S, directedSegment, directedSegment, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro t ht
  simp [fn, add_comm, mul_comm]

@[simp] theorem pe_det (x : ℝ) (p q : CPoly) :
    pe x (cDet p q) = cross (ce x p) (ce x q) := by simp [cDet, cross]
@[simp] theorem pe_norm (x : ℝ) (p : CPoly) :
    pe x (cNorm p) = Complex.normSq (ce x p) := by simp [cNorm, Complex.normSq_apply]

theorem disk_witness_sound (x : ℝ) (M : Int) (D : ZPoly) (p q : Map)
    (hx : 0 ≤ x) (hM : 0 < M) (hd : p.d = q.d)
    (hp : good x D p) (hq : good x D q) (h : pp (2*p.d) (diskPoly D p q) = true) :
    Disjoint (fn x M p '' K) (fn x M q '' K) := by
  have hg := pe_pos_of_check x hx h
  simp [diskPoly] at hg
  rw [show (10000 : ℝ) = 100^2 by norm_num, show (169744 : ℝ) = 16 * 103^2 by norm_num] at hg
  have hq' : Complex.normSq (ce x q.m) = pe x D ^ p.d := by
    simpa [good, hd] using hq
  have hNorm : ‖ce x q.m‖ = ‖ce x p.m‖ := by
    rw [Complex.norm_def, Complex.norm_def, hp, hq']
  change Disjoint (scaledImage (103/100) (denominator x M p.d) (ce x p.m) (ce x p.c))
    (scaledImage (103/100) (denominator x M q.d) (ce x q.m) (ce x q.c))
  rw [← hd]
  apply disk_separated _ ‖ce x p.m‖ _ _ _ _ _ (norm_nonneg _) (den_pos hx hM _).ne' le_rfl hNorm.le
  rw [Complex.sq_norm, hp]
  have hc : (16 : ℝ) * (103 / 100)^2 = 169744/10000 := by norm_num
  rw [hc]
  have he : 2 * (ce x p.c - ce x q.c) + (ce x p.m - ce x q.m) =
      2 * (ce x p.c - ce x q.c) + ce x p.m - ce x q.m := by ring
  rw [he] at hg
  nlinarith only [hg]

theorem segment_witness_sound (x : ℝ) (M : Int) (p q : Map)
    (hx : 0 ≤ x) (hM : 0 < M) (hd : p.d = q.d)
    (s : Int) (hs : s = 1 ∨ s = -1)
    (h : segmentPos p.d p q s = true) :
    Disjoint (fn x M p '' S) (fn x M q '' S) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h₁,h₂⟩
  have a := pe_pos_of_check x hx h₁
  have b := pe_pos_of_check x hx h₂
  simp at a b
  rw [fn_S_image, fn_S_image, ← hd]
  apply scale_image_disjoint _ _ _ (den_ne hx hM p.d)
  apply segment_separated
  rcases hs with hs|hs
  · subst s
    simp at a b
    exact Or.inl ⟨a,b⟩
  · subst s
    simp at a b
    exact Or.inr ⟨a,b⟩

theorem witness_sound (x : ℝ) (M : Int) (D : ZPoly) (p q : Map) (c : Char)
    (hx : 0 ≤ x) (hM : 0 < M) (hp : good x D p) (hq : good x D q)
    (h : witness D p q c = true) :
    if c == '0' then Disjoint (fn x M p '' K) (fn x M q '' K)
    else Disjoint (fn x M p '' S) (fn x M q '' S) := by
  unfold witness at h
  split at h
  · contradiction
  · rename_i hneq
    have hd : p.d = q.d := by simpa using hneq
    split at h
    · simpa using disk_witness_sound x M D p q hx hM hd hp hq h
    · simpa using segment_witness_sound x M p q hx hM hd 1 (Or.inl rfl) h
    · simpa using segment_witness_sound x M p q hx hM hd (-1) (Or.inr rfl) h
    · rw [hd] at h
      simpa using (segment_witness_sound x M q p hx hM hd.symm 1 (Or.inl rfl) h).symm
    · rw [hd] at h
      simpa using (segment_witness_sound x M q p hx hM hd.symm (-1) (Or.inr rfl) h).symm
    · contradiction

end DragonConcrete
namespace DragonConcrete
open DragonGeometryBridge

theorem visit_sound (x : ℝ) (M : Int) (D : ZPoly) (f g : Map)
    (hx : 0 ≤ x) (hM : 0 < M) (hf : good x D f) (hg : good x D g)
    (k : Nat) (p q : Map) (l t : List Char)
    (hp : good x D p) (hq : good x D q)
    (h : visit M D f g k p q l = some t) :
    Cert (fn x M f) (fn x M g) S K (fn x M p) (fn x M q) := by
  induction k generalizing p q l t with
  | zero => simp [visit] at h
  | succ k ih =>
    cases l with
    | nil => simp [visit] at h
    | cons c rest =>
      simp only [visit] at h
      split at h
      · rename_i hw
        have hs := witness_sound x M D p q c hx hM hp hq hw
        split at h
        · rename_i h₀
          exact Cert.leaf _ _ (by simpa [h₀] using hs)
        · rename_i h₀
          change ((visit M D f g k (compose M p f) (compose M q f) rest).bind fun aa =>
            (visit M D f g k (compose M p f) (compose M q g) aa).bind fun bb =>
            (visit M D f g k (compose M p g) (compose M q f) bb).bind fun cc =>
            visit M D f g k (compose M p g) (compose M q g) cc) = some t at h
          simp only [Option.bind_eq_some] at h
          obtain ⟨u, hu, v, hv, w, hw, ht⟩ := h
          apply Cert.branch _ _ (by simpa [h₀] using hs)
          · rw [← fn_comp x M hx hM, ← fn_comp x M hx hM]
            exact ih _ _ _ _ (good_comp _ _ _ _ _ hp hf) (good_comp _ _ _ _ _ hq hf) hu
          · rw [← fn_comp x M hx hM, ← fn_comp x M hx hM]
            exact ih _ _ _ _ (good_comp _ _ _ _ _ hp hf) (good_comp _ _ _ _ _ hq hg) hv
          · rw [← fn_comp x M hx hM, ← fn_comp x M hx hM]
            exact ih _ _ _ _ (good_comp _ _ _ _ _ hp hg) (good_comp _ _ _ _ _ hq hf) hw
          · rw [← fn_comp x M hx hM, ← fn_comp x M hx hM]
            exact ih _ _ _ _ (good_comp _ _ _ _ _ hp hg) (good_comp _ _ _ _ _ hq hg) ht
      · contradiction

end DragonConcrete
namespace DragonConcrete
open DragonGeometryBridge

def rootPair (L U M : Int) (r : Nat) : Map × Map :=
  let f := mpF L U M
  let g := mpG L U M
  let t := mpT L U M
  let u := mpU L U M
  match r with
  | 0 => (compose M f f,compose M g f)
  | 1 => (compose M f f,compose M g g)
  | 2 => (compose M f g,compose M g f)
  | 3 => (compose M t f,compose M u g)
  | 4 => (compose M t g,compose M u f)
  | _ => (compose M t g,compose M u g)

theorem rootPair_good (x : ℝ) (L U M : Int) (r : Nat) :
    good x (dpoly L U M) (rootPair L U M r).1 ∧ good x (dpoly L U M) (rootPair L U M r).2 := by
  unfold rootPair
  dsimp only
  split <;> constructor <;> apply good_comp <;>
    first | apply good_F | apply good_G | apply good_T | apply good_U

theorem check_sound (x : ℝ) (L U M : Int) (r : Nat) (txt : String) (hx : 0 ≤ x) (hM : 0 < M)
    (h : check L U M r txt = true) :
    Cert (fn x M (mpF L U M)) (fn x M (mpG L U M)) S K
      (fn x M (rootPair L U M r).1) (fn x M (rootPair L U M r).2) := by
  have hg := rootPair_good x L U M r
  apply visit_sound x M (dpoly L U M) (mpF L U M) (mpG L U M) hx hM
    (good_F _ _ _ _) (good_G _ _ _ _) 18 _ _ txt.toList [] hg.1 hg.2
  exact beq_iff_eq.1 h

end DragonConcrete
namespace DragonConcrete
open DragonGeometryBridge

noncomputable def hParam (x : ℝ) (L U M : Int) : ℝ := pe x (ww L U) / (2 * coordinate x M)

theorem fn_F_eq (x : ℝ) (L U M : Int) (hx : 0 ≤ x) (hM : 0 < M) :
    fn x M (mpF L U M) = DragonCertificate.f (hParam x L U M) := by
  funext z
  have hA := (coord_pos x M hx hM).ne'
  apply Complex.ext <;> simp only [fn, mpF, ce_re, ce_im, ze, denominator, pow_one,
    hParam, DragonCertificate.f, DragonCertificate.a, Complex.mul_re, Complex.mul_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im] <;>
    simp only [coordinate, pe] at hA ⊢ <;> field_simp <;> ring

theorem fn_G_eq (x : ℝ) (L U M : Int) (hx : 0 ≤ x) (hM : 0 < M) :
    fn x M (mpG L U M) = DragonCertificate.g (hParam x L U M) := by
  funext z
  have hA := (coord_pos x M hx hM).ne'
  apply Complex.ext <;> simp only [fn, mpG, ce_re, ce_im, denominator, pow_one, pe_neg, pe_scale,
    hParam, DragonCertificate.g, DragonCertificate.a, Complex.mul_re, Complex.mul_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re,Complex.one_im] <;>
    simp [coordinate, aa, pe] at hA ⊢ <;> field_simp <;> ring

noncomputable def mT (h : ℝ) (z : ℂ) : ℂ := -(Complex.normSq (DragonCertificate.a h) : ℂ) * z
noncomputable def mU (h : ℝ) (z : ℂ) : ℂ := (star (DragonCertificate.a h))^2 * z

theorem fn_T_eq (x : ℝ) (L U M : Int) (hx : 0 ≤ x) (hM : 0 < M) :
    fn x M (mpT L U M) = mT (hParam x L U M) := by
  funext z
  have hA := (coord_pos x M hx hM).ne'
  apply Complex.ext <;> simp only [fn, mpT, ce_re, ce_im, ze, denominator, hParam, mT,
    DragonCertificate.a, Complex.mul_re, Complex.mul_im, Complex.normSq_apply,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    pe_neg, pe_mul, pe_add] <;>
    simp only [coordinate, pe] at hA ⊢ <;> field_simp <;> ring

theorem fn_U_eq (x : ℝ) (L U M : Int) (hx : 0 ≤ x) (hM : 0 < M) :
    fn x M (mpU L U M) = mU (hParam x L U M) := by
  funext z
  have hA := (coord_pos x M hx hM).ne'
  change ((ce x (cMul (aa M,pNeg (ww L U)) (aa M,pNeg (ww L U)))) * z + ce x ze) /
    (denominator x M 2 : ℂ) = _
  rw [ce_mul, ce_zero, add_zero]
  apply Complex.ext <;> simp only [ce_re, ce_im, pe_neg, pe, denominator, hParam, mU, pow_two,
    DragonCertificate.a, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
    simp only [coordinate] at hA ⊢ <;> simp at ⊢ <;> field_simp <;> ring

end DragonConcrete
namespace DragonConcrete
open DragonGeometryBridge (Cert directedSegment certificate_all_stages disk)
open DragonCertificate (a f g stage)

theorem stage_bridge (h : ℝ) (n : Nat) : DragonGeometryBridge.stage (f h) (g h) S n = stage h n := by
  induction n with
  | zero =>
    simp only [DragonGeometryBridge.stage, stage, S, directedSegment]
    congr 1
    funext t
    simp
  | succ n ih => rw [DragonGeometryBridge.stage, stage, ih]

theorem cert_to_separation {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 9/20) (p q : ℂ → ℂ)
    (hc : Cert (f h) (g h) S K p q) (n : Nat) :
    Disjoint (p '' stage h n) (q '' stage h n) := by
  have hK : ∀ n, DragonGeometryBridge.stage (f h) (g h) S n ⊆ K := by
    intro n z hz
    rw [stage_bridge] at hz
    simpa [K, disk, DragonCertificate.center] using DragonCertificate.all_stages_in_disk h h₀ h₁ n hz
  rw [← stage_bridge h n]
  exact certificate_all_stages _ _ _ _ _ _ hK hc n

theorem f_f_g_g_endpoints (h : ℝ) :
    f h 0 = 0 ∧ f h 1 = a h ∧ g h 0 = 1 ∧ g h 1 = a h := by
  refine ⟨by simp [f],by simp [f],by simp [g],?_⟩
  have ha := DragonCertificate.a_add_star h
  simp only [g, mul_one]
  linear_combination -ha

theorem stage_has_endpoints (h : ℝ) (n : Nat) : 0 ∈ stage h n ∧ 1 ∈ stage h n := by
  induction n with
  | zero =>
    refine ⟨⟨0, by norm_num, by norm_num⟩,⟨1, by norm_num, by norm_num⟩⟩
  | succ n ih =>
    rw [stage]
    obtain ⟨hf, _, hg, _⟩ := f_f_g_g_endpoints h
    exact ⟨Or.inl ⟨0,ih.1,hf⟩,Or.inr ⟨0,ih.1,hg⟩⟩

theorem fG (h : ℝ) (z : ℂ) : f h (g h z) = a h + mT h z := by
  have hstar : a h * star (a h) = (Complex.normSq (a h) : ℂ) := by
    exact Complex.mul_conj _
  simp only [f,g,mT,mul_sub,mul_one, ← mul_assoc,hstar]
  ring

theorem gG (h : ℝ) (z : ℂ) : g h (g h z) = a h + mU h z := by
  have ha : a h + star (a h) = 1 := DragonCertificate.a_add_star h
  simp only [g,mU,mul_sub,mul_one, ← mul_assoc, pow_two]
  linear_combination -ha

theorem tf (h : ℝ) (z : ℂ) : mT h (f h z) = a h * mT h z := by simp [mT,f]; ring
theorem uf (h : ℝ) (z : ℂ) : mU h (f h z) = a h * mU h z := by simp [mU,f]; ring

theorem mTU_base (h : ℝ) (hh : 0 < h) {z w : ℂ}
    (hz : z ∈ stage h 0) (hw : w ∈ stage h 0) (he : mT h z = mU h w) : mT h z = 0 := by
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨t, ht, rfl⟩ := hw
  have hi := congrArg Complex.im he
  simp [mT,mU,a,pow_two,Complex.mul_re,Complex.mul_im] at hi
  have ht0 : t = 0 := by
    rcases hi with hi | hi
    · linarith
    · exact hi
  rw [ht0] at he
  simpa [mU] using he

def Four (h : ℝ) : Prop := ∀ n,
    Disjoint ((f h ∘ f h) '' stage h n) ((g h ∘ f h) '' stage h n) ∧
    Disjoint ((f h ∘ f h) '' stage h n) ((g h ∘ g h) '' stage h n) ∧
    Disjoint ((f h ∘ g h) '' stage h n) ((g h ∘ f h) '' stage h n)

def Six (h : ℝ) : Prop := ∀ n,
    Disjoint ((mT h ∘ f h) '' stage h n) ((mU h ∘ g h) '' stage h n) ∧
    Disjoint ((mT h ∘ g h) '' stage h n) ((mU h ∘ f h) '' stage h n) ∧
    Disjoint ((mT h ∘ g h) '' stage h n) ((mU h ∘ g h) '' stage h n)

theorem mTU_all (h : ℝ) (hh : 0 < h) (hsix : Six h) :
    ∀ n z w, z ∈ stage h n → w ∈ stage h n → mT h z = mU h w → mT h z = 0 := by
  have ha : a h ≠ 0 := by
    intro he
    have e := congrArg Complex.re he
    norm_num [a] at e
  intro n
  induction n with
  | zero => exact fun z w hz hw he => mTU_base h hh hz hw he
  | succ n ih =>
    intro z w hz hw he
    rw [stage] at hz hw
    rcases hz with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩ <;> rcases hw with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩
    · rw [tf,uf] at he
      rw [tf, ih z w hz hw (mul_left_cancel₀ ha he),mul_zero]
    · exact False.elim (Set.disjoint_left.mp (hsix n).1 ⟨z,hz,rfl⟩ ⟨w,hw,he.symm⟩)
    · exact False.elim (Set.disjoint_left.mp (hsix n).2.1 ⟨z,hz,rfl⟩ ⟨w,hw,he.symm⟩)
    · exact False.elim (Set.disjoint_left.mp (hsix n).2.2 ⟨z,hz,rfl⟩ ⟨w,hw,he.symm⟩)

theorem fG_base (h : ℝ) (hh : 0 < h) {z w : ℂ}
    (hz : z ∈ stage h 0) (hw : w ∈ stage h 0) (he : f h z = g h w) : f h z = a h := by
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨t, ht, rfl⟩ := hw
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp [f,g,a,Complex.mul_re,Complex.mul_im] at hi hr
  have e : s = t := hi.resolve_right hh.ne'
  have e' : s = 1 := by linarith
  rw [e']
  simp [f]

theorem junction_only (h : ℝ) (hh : 0 < h) (h4 : Four h) (h6 : Six h) (n : Nat) :
    f h '' stage h n ∩ g h '' stage h n = {a h} := by
  ext z
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,⟨d,hd,he⟩⟩
    apply Set.mem_singleton_iff.mpr
    cases n with
    | zero => exact fG_base h hh hb hd he.symm
    | succ n =>
      rw [stage] at hb hd
      rcases hb with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩ <;> rcases hd with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · exact False.elim (Set.disjoint_left.mp (h4 n).1 ⟨b,hb,rfl⟩ ⟨d,hd,he⟩)
      · exact False.elim (Set.disjoint_left.mp (h4 n).2.1 ⟨b,hb,rfl⟩ ⟨d,hd,he⟩)
      · exact False.elim (Set.disjoint_left.mp (h4 n).2.2 ⟨b,hb,rfl⟩ ⟨d,hd,he⟩)
      · rw [fG]
        rw [gG,fG] at he
        rw [mTU_all h hh h6 n b d hb hd (add_left_cancel he.symm),add_zero]
  · rintro rfl
    obtain ⟨_,hf,_,hg⟩ := f_f_g_g_endpoints h
    exact ⟨⟨1,(stage_has_endpoints h n).2,hf⟩,⟨1,(stage_has_endpoints h n).2,hg⟩⟩

end DragonConcrete
#print axioms DragonConcrete.check_sound
#print axioms DragonConcrete.junction_only

namespace DragonConcrete
open DragonCertificate (a f g stage)

theorem junction_of_six_checks (x : ℝ) (L U M : Int) (hx : 0 ≤ x) (hM : 0 < M)
    (hpos : 0 < hParam x L U M) (hmax : hParam x L U M ≤ 9/20)
    (s0 s1 s2 s3 s4 s5 : String)
    (c0 : check L U M 0 s0 = true) (c1 : check L U M 1 s1 = true)
    (c2 : check L U M 2 s2 = true) (c3 : check L U M 3 s3 = true)
    (c4 : check L U M 4 s4 = true) (c5 : check L U M 5 s5 = true)
    (n : Nat) :
    f (hParam x L U M) '' stage (hParam x L U M) n ∩
      g (hParam x L U M) '' stage (hParam x L U M) n = {a (hParam x L U M)} := by
  have b0 := check_sound x L U M 0 s0 hx hM c0
  have b1 := check_sound x L U M 1 s1 hx hM c1
  have b2 := check_sound x L U M 2 s2 hx hM c2
  have b3 := check_sound x L U M 3 s3 hx hM c3
  have b4 := check_sound x L U M 4 s4 hx hM c4
  have b5 := check_sound x L U M 5 s5 hx hM c5
  simp only [rootPair, fn_comp x M hx hM, fn_F_eq x L U M hx hM, fn_G_eq x L U M hx hM,
    fn_T_eq x L U M hx hM, fn_U_eq x L U M hx hM] at b0 b1 b2 b3 b4 b5
  apply junction_only _ hpos _ _ n
  · intro k
    exact ⟨cert_to_separation hpos.le hmax _ _ b0 k, cert_to_separation hpos.le hmax _ _ b1 k,
      cert_to_separation hpos.le hmax _ _ b2 k⟩
  · intro k
    exact ⟨cert_to_separation hpos.le hmax _ _ b3 k, cert_to_separation hpos.le hmax _ _ b4 k,
      cert_to_separation hpos.le hmax _ _ b5 k⟩

end DragonConcrete
#print axioms DragonConcrete.junction_of_six_checks


namespace DragonConcrete
open DragonCertificate (a f g stage)

noncomputable def traversal (h : ℝ) : Nat → ℝ → ℂ
  | 0 => Complex.ofReal
  | n+1 => fun t => if t ≤ 1/2 then f h (traversal h n (2*t))
                    else g h (traversal h n (2-2*t))

theorem traversal_endpoints (h : ℝ) (n : Nat) :
    traversal h n 0 = 0 ∧ traversal h n 1 = 1 := by
  induction n with
  | zero => norm_num [traversal]
  | succ n ih =>
    obtain ⟨hf, _, hg, _⟩ := f_f_g_g_endpoints h
    constructor <;> norm_num [traversal,ih.1,hf,hg]

theorem traversal_continuous (h : ℝ) (n : Nat) : Continuous (traversal h n) := by
  induction n with
  | zero => exact Complex.continuous_ofReal
  | succ n ih =>
    have hf : Continuous (f h) := by unfold f; fun_prop
    have hg : Continuous (g h) := by unfold g; fun_prop
    have hl : Continuous (fun t : ℝ => f h (traversal h n (2*t))) := hf.comp (ih.comp (by fun_prop))
    have hr : Continuous (fun t : ℝ => g h (traversal h n (2-2*t))) := hg.comp (ih.comp (by fun_prop))
    unfold traversal
    refine hl.if_le hr continuous_id continuous_const ?_
    intro t ht
    change t = 1/2 at ht
    rw [ht]
    obtain ⟨_, hfa, _, hga⟩ := f_f_g_g_endpoints h
    norm_num [(traversal_endpoints h n).2,hfa,hga]

theorem traversal_mem (h : ℝ) (n : Nat) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    traversal h n t ∈ stage h n := by
  induction n generalizing t with
  | zero => exact ⟨t,ht,rfl⟩
  | succ n ih =>
    simp only [traversal,stage]
    split
    · rename_i hhalf
      have h2 : 2*t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
      exact Or.inl ⟨_,ih h2,rfl⟩
    · rename_i hhalf
      have h2 : 2-2*t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [lt_of_not_ge hhalf]⟩
      exact Or.inr ⟨_,ih h2,rfl⟩

private theorem a_ne_zero (h : ℝ) : a h ≠ 0 := by
  intro he
  have e := congrArg Complex.re he
  norm_num [a] at e

private theorem f_inj (h : ℝ) : Function.Injective (f h) := fun _ _ e => mul_left_cancel₀ (a_ne_zero h) e
private theorem g_inj (h : ℝ) : Function.Injective (g h) := by
  intro z w e
  apply mul_left_cancel₀ (a := star (a h)) (by simpa using a_ne_zero h)
  unfold g at e
  linear_combination -e

theorem traversal_injective (h : ℝ)
    (hJ : ∀ n, f h '' stage h n ∩ g h '' stage h n = {a h}) (n : Nat) :
    Set.InjOn (traversal h n) (Set.Icc (0:ℝ) 1) := by
  induction n with
  | zero =>
    intro s hs t ht e
    exact Complex.ofReal_injective e
  | succ n ih =>
    have hL : ∀ (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 → s ≤ 1/2 → 2*s ∈ Set.Icc (0:ℝ) 1 := by
      intro s hs h
      exact ⟨by linarith [hs.1],by linarith⟩
    have hR : ∀ (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 → ¬t ≤ 1/2 → 2-2*t ∈ Set.Icc (0:ℝ) 1 := by
      intro t ht h
      exact ⟨by linarith [ht.2],by linarith [lt_of_not_ge h]⟩
    have hcross : ∀ (s t : ℝ), s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → s ≤ 1/2 →
        ¬t ≤ 1/2 → f h (traversal h n (2*s)) ≠ g h (traversal h n (2-2*t)) := by
      intro s t hs ht hl hr e
      have hz : g h (traversal h n (2-2*t)) ∈ ({a h} : Set ℂ) := by
        rw [←hJ n]
        exact ⟨⟨_,traversal_mem h n (hL s hs hl),e⟩,⟨_,traversal_mem h n (hR t ht hr),rfl⟩⟩
      obtain ⟨_,_,_,hga⟩ := f_f_g_g_endpoints h
      have ee : traversal h n (2-2*t) = traversal h n 1 := g_inj h <| by
        rw [(traversal_endpoints h n).2, hga]
        exact Set.mem_singleton_iff.mp hz
      have hteq := ih (hR t ht hr) (by norm_num : (1:ℝ) ∈ Set.Icc 0 1) ee
      apply hr
      linarith
    intro s hs t ht e
    by_cases hls : s ≤ 1/2 <;> by_cases hlt : t ≤ 1/2
    · simp only [traversal,if_pos hls,if_pos hlt] at e
      have eq := ih (hL s hs hls) (hL t ht hlt) (f_inj h e)
      linarith
    · simp only [traversal,if_pos hls,if_neg hlt] at e
      exact (hcross s t hs ht hls hlt e).elim
    · simp only [traversal,if_neg hls,if_pos hlt] at e
      exact (hcross t s ht hs hlt hls e.symm).elim
    · simp only [traversal,if_neg hls,if_neg hlt] at e
      have eq := ih (hR s hs hls) (hR t ht hlt) (g_inj h e)
      linarith

theorem traversal_image_eq (h : ℝ) (n : Nat) :
    traversal h n '' Set.Icc (0:ℝ) 1 = stage h n := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact traversal_mem h n ht
  · induction n with
    | zero => exact fun _ hz => hz
    | succ n ih =>
      intro z hz
      rw [stage] at hz
      rcases hz with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩ <;> obtain ⟨t,ht,rfl⟩ := ih hz
      · have hl : t/2 ≤ 1/2 := by linarith [ht.2]
        have t':2*(t/2)=t := by ring
        exact ⟨t/2,⟨by linarith [ht.1],by linarith⟩,by simp only [traversal,if_pos hl,t']⟩
      · refine ⟨1-t/2,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
        by_cases he : t = 1
        · obtain ⟨_,hfa,_,hga⟩ := f_f_g_g_endpoints h
          rw [he]
          norm_num [traversal,(traversal_endpoints h n).2,hfa,hga]
        · have hl : ¬1-t/2 ≤ 1/2 := by
            have := lt_of_le_of_ne ht.2 he
            linarith
          have t' : 2-2*(1-t/2)=t := by ring
          simp only [traversal,if_neg hl,t']

theorem traversal_simple_of_six_checks (x : ℝ) (L U M : Int) (hx : 0 ≤ x) (hM : 0 < M)
    (hpos : 0 < hParam x L U M) (hmax : hParam x L U M ≤ 9/20)
    (s0 s1 s2 s3 s4 s5 : String)
    (c0 : check L U M 0 s0 = true) (c1 : check L U M 1 s1 = true)
    (c2 : check L U M 2 s2 = true) (c3 : check L U M 3 s3 = true)
    (c4 : check L U M 4 s4 = true) (c5 : check L U M 5 s5 = true)
    (n : Nat) :
    let h := hParam x L U M
    Continuous (traversal h n) ∧ Set.InjOn (traversal h n) (Set.Icc (0:ℝ) 1) ∧
      traversal h n '' Set.Icc (0:ℝ) 1 = stage h n := by
  exact ⟨traversal_continuous _ _, traversal_injective _ (junction_of_six_checks x L U M hx hM hpos hmax
    s0 s1 s2 s3 s4 s5 c0 c1 c2 c3 c4 c5) n, traversal_image_eq _ _⟩

end DragonConcrete
#print axioms DragonConcrete.traversal_simple_of_six_checks


namespace DragonConcrete
open DragonCertificate (stage)

theorem exists_pullback (h : ℝ) (L U M : Int) (hM : 0 < M)
    (hl : (L:ℝ) ≤ 2*(M:ℝ)*h) (hu : 2*(M:ℝ)*h < (U:ℝ)) :
    ∃ x : ℝ, 0 ≤ x ∧ hParam x L U M = h := by
  let x : ℝ := (2*(M:ℝ)*h-(L:ℝ))/((U:ℝ)-2*(M:ℝ)*h)
  have hd : 0 < (U:ℝ)-2*(M:ℝ)*h := sub_pos.mpr hu
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hd.le
  refine ⟨x,hx,?_⟩
  have hn : 0 < 2 * coordinate x M := mul_pos (by norm_num) (coord_pos x M hx hM)
  have he : x * ((U:ℝ)-2*(M:ℝ)*h)=2*(M:ℝ)*h-(L:ℝ) := div_mul_cancel₀ _ hd.ne'
  rw [hParam,div_eq_iff hn.ne']
  simp only [ww,pe,mul_zero,add_zero,coord_eq]
  linear_combination he

theorem traversal_simple_in_cell (h : ℝ) (L U M : Int) (hM : 0 < M)
    (hpos : 0 < h) (hmax : h ≤ 9/20)
    (hl : (L:ℝ) ≤ 2*(M:ℝ)*h) (hu : 2*(M:ℝ)*h < (U:ℝ))
    (s0 s1 s2 s3 s4 s5 : String)
    (c0 : check L U M 0 s0 = true) (c1 : check L U M 1 s1 = true)
    (c2 : check L U M 2 s2 = true) (c3 : check L U M 3 s3 = true)
    (c4 : check L U M 4 s4 = true) (c5 : check L U M 5 s5 = true) (n : Nat) :
    Continuous (traversal h n) ∧ Set.InjOn (traversal h n) (Set.Icc (0:ℝ) 1) ∧
      traversal h n '' Set.Icc (0:ℝ) 1 = stage h n := by
  obtain ⟨x,hx,he⟩ := exists_pullback h L U M hM hl hu
  have ht := traversal_simple_of_six_checks x L U M hx hM (by rwa [he]) (by rwa [he])
    s0 s1 s2 s3 s4 s5 c0 c1 c2 c3 c4 c5 n
  dsimp only at ht
  rwa [he] at ht

end DragonConcrete
#print axioms DragonConcrete.traversal_simple_in_cell

theorem root860_0 : DragonConcrete.check 860 861 1000 0 "20000" = true := by decide +kernel
#print axioms root860_0
theorem root860_1 : DragonConcrete.check 860 861 1000 1 "20000" = true := by decide +kernel
#print axioms root860_1
theorem root860_2 : DragonConcrete.check 860 861 1000 2 "10110000020000000" = true := by decide +kernel
#print axioms root860_2

theorem root860_4 : DragonConcrete.check 860 861 1000 4 "100200000" = true := by decide +kernel
#print axioms root860_4
theorem root860_5 : DragonConcrete.check 860 861 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root860_5
theorem root860_3 : DragonConcrete.check 860 861 1000 3 "110200002000022000000014000020030000020000222000000001100020000100002000000202000004100001000000400031110000000000000" = true := by decide +kernel

namespace DragonConcrete
theorem traversal_simple_first_cell (h : ℝ) (hl : 43/100 ≤ h) (hu : h < 861/2000) (n : Nat) :
    Continuous (traversal h n) ∧ Set.InjOn (traversal h n) (Set.Icc (0:ℝ) 1) ∧
      traversal h n '' Set.Icc (0:ℝ) 1 = DragonCertificate.stage h n := by
  refine traversal_simple_in_cell h 860 861 1000 (by norm_num) (by linarith) (by linarith)
    ?_ ?_ _ _ _ _ _ _ root860_0 root860_1 root860_2 root860_3 root860_4 root860_5 n
  · norm_num
    linarith
  · norm_num
    linarith
end DragonConcrete
#print axioms DragonConcrete.traversal_simple_first_cell



namespace DragonConcrete
open DragonCertificate (stage)

theorem traversal_simple_full_interval_of_verified_rows
    (row : Int → Fin 6 → String) (point : Fin 6 → String)
    (verified : ∀ L : Int, 860 ≤ L → L < 900 → ∀ r : Fin 6,
      check L (L+1) 1000 r.val (row L r) = true)
    (verifiedPoint : ∀ r : Fin 6, check 9 9 10 r.val (point r) = true)
    (h : ℝ) (hl : 43/100 ≤ h) (hu : h ≤ 9/20) (n : Nat) :
    Continuous (traversal h n) ∧ Set.InjOn (traversal h n) (Set.Icc (0:ℝ) 1) ∧
      traversal h n '' Set.Icc (0:ℝ) 1 = stage h n := by
  by_cases he : h = 9/20
  · have zeroParam : hParam 0 9 9 10 = h := by
      rw [he]
      norm_num [hParam,coord_eq,ww,pe]
    have result := traversal_simple_of_six_checks 0 9 9 10 (by norm_num) (by norm_num)
      (by rw [zeroParam]; linarith) (by rwa [zeroParam])
      (point 0) (point 1) (point 2) (point 3) (point 4) (point 5)
      (verifiedPoint 0) (verifiedPoint 1) (verifiedPoint 2) (verifiedPoint 3)
      (verifiedPoint 4) (verifiedPoint 5) n
    dsimp only at result
    rwa [zeroParam] at result
  · let L : Int := ⌊2000*h⌋
    have hLe : (L:ℝ) ≤ 2000*h := Int.floor_le _
    have hLt : 2000*h < (L:ℝ)+1 := Int.lt_floor_add_one _
    have hLow : (860:Int) ≤ L := Int.le_floor.2 (by norm_num; linarith)
    have hHigh : L < (900:Int) := by
      exact_mod_cast (show (L:ℝ) < 900 by linarith [lt_of_le_of_ne hu he])
    refine traversal_simple_in_cell h L (L+1) 1000 (by norm_num) (by linarith) hu
      (by norm_num; linarith) (by norm_num; linarith) _ _ _ _ _ _
      (verified L hLow hHigh 0) (verified L hLow hHigh 1) (verified L hLow hHigh 2)
      (verified L hLow hHigh 3) (verified L hLow hHigh 4) (verified L hLow hHigh 5) n

end DragonConcrete
#print axioms DragonConcrete.traversal_simple_full_interval_of_verified_rows

