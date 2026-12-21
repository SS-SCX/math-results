import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace StaircaseHorizontal

def X (Y : ℝ → ℝ) (t : ℝ) : ℝ := t-Y t

def diagonalC (upper lower : ℝ → ℝ) (t : ℝ) : ℝ := upper t+lower t-t

def diagonalD (upper lower : ℝ → ℝ) (t : ℝ) : ℝ := upper t-lower t

noncomputable def width (n : ℝ) (C : ℝ → ℝ) : ℝ := (n-C n)/2

def fiber (Y : ℝ → ℝ) (n x : ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 n ∧ X Y t = x}

theorem common_endpoint_width (upper lower : ℝ → ℝ) (n : ℝ)
    (hend : upper n = lower n) :
    X upper n = width n (diagonalC upper lower) ∧
    X lower n = width n (diagonalC upper lower) := by
  unfold X width diagonalC
  rw [hend]
  constructor <;> ring

theorem upper_clock (upper lower : ℝ → ℝ) (x t : ℝ) (ht : X upper t = x) :
    t = 2*x+diagonalC upper lower t+diagonalD upper lower t := by
  unfold X at ht
  unfold diagonalC diagonalD
  linarith only [ht]

theorem lower_clock (upper lower : ℝ → ℝ) (x t : ℝ) (ht : X lower t = x) :
    t = 2*x+diagonalC upper lower t-diagonalD upper lower t := by
  unfold X at ht
  unfold diagonalC diagonalD
  linarith only [ht]

theorem fiber_nonempty (Y : ℝ → ℝ) (n w s : ℝ) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hzero : Y 0 = 0) (hend : X Y n = w) (hC : ContinuousOn Y (Icc 0 n))
    (hs : s ∈ Icc 0 1) : (fiber Y n (s*w)).Nonempty := by
  have hχ : ContinuousOn (X Y) (Icc 0 n) := continuous_id.continuousOn.sub hC
  have hstart : X Y 0 = 0 := by simp [X, hzero]
  have hx : s*w ∈ Icc (X Y 0) (X Y n) := by
    rw [hstart,hend]
    exact ⟨mul_nonneg hs.1 hw, by nlinarith only [mul_le_mul_of_nonneg_right hs.2 hw]⟩
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hn hχ hx
  exact ⟨t,ht,heq⟩

theorem time_identity (C F : ℝ → ℝ) (n s t : ℝ)
    (ht : t = 2*(s*width n C)+C t+F t) :
    t-n*s = C t-s*C n+F t := by
  unfold width at ht
  linarith only [ht]

theorem signed_clock_bound (C F : ℝ → ℝ) (n s t M N : ℝ) (hs : s ∈ Icc 0 1)
    (ht : t = 2*(s*width n C)+C t+F t)
    (hCt : |C t| ≤ M) (hCn : |C n| ≤ M) (hF : |F t| ≤ N) :
    |t-n*s| ≤ 2*M+N := by
  have hsC : |s*C n| ≤ M := by
    rw [abs_mul, abs_of_nonneg hs.1]
    calc
      s*|C n| ≤ 1*|C n| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
      _ ≤ M := by simpa using hCn
  rw [time_identity C F n s t ht]
  calc
    |C t-s*C n+F t| ≤ |C t-s*C n|+|F t| := abs_add_le _ _
    _ ≤ |C t|+|s*C n|+|F t| := add_le_add_right (abs_sub _ _) _
    _ ≤ 2*M+N := by linarith only [hCt, hsC, hF]

theorem chord_deviation (C F : ℝ → ℝ) (n s t : ℝ)
    (ht : t = 2*(s*width n C)+C t+F t) :
    (t-s*width n C) - (n-width n C)*s = C t-s*C n+F t := by
  rw [← time_identity C F n s t ht]
  ring

theorem normalized_fiber_bounds (upper lower : ℝ → ℝ) (n s M N : ℝ)
    (hn : 0 < n) (hs : s ∈ Icc 0 1)
    (hC : ∀ t ∈ Icc 0 n, |diagonalC upper lower t| ≤ M)
    (hD : ∀ t ∈ Icc 0 n, |diagonalD upper lower t| ≤ N)
    (tp tm : ℝ)
    (hp : tp ∈ fiber upper n (s*width n (diagonalC upper lower)))
    (hm : tm ∈ fiber lower n (s*width n (diagonalC upper lower))) :
    |tp/n-s| ≤ (2*M+N)/n ∧ |tm/n-s| ≤ (2*M+N)/n := by
  have hconv (t : ℝ) (h : |t-n*s| ≤ 2*M+N) : |t/n-s| ≤ (2*M+N)/n := by
    rw [show t/n-s = (t-n*s)/n by field_simp, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right h hn.le
  have hnmem : n ∈ Icc 0 n := right_mem_Icc.mpr hn.le
  obtain ⟨hpt,hpx⟩ := hp
  obtain ⟨hmt,hmx⟩ := hm
  constructor
  · apply hconv
    exact signed_clock_bound _ _ n s tp M N hs
      (upper_clock upper lower _ tp hpx) (hC tp hpt) (hC n hnmem) (hD tp hpt)
  · apply hconv
    apply signed_clock_bound (diagonalC upper lower) (fun t => -diagonalD upper lower t)
      n s tm M N hs
    · simpa only [sub_eq_add_neg] using lower_clock upper lower _ tm hmx
    · exact hC tm hmt
    · exact hC n hnmem
    · simpa only [abs_neg] using hD tm hmt

theorem stripe_exact (upper lower : ℝ → ℝ) (n s tp tm : ℝ)
    (hp : tp ∈ fiber upper n (s*width n (diagonalC upper lower)))
    (hm : tm ∈ fiber lower n (s*width n (diagonalC upper lower))) :
    upper tp-lower tm =
      diagonalC upper lower tp-diagonalC upper lower tm +
        diagonalD upper lower tp+diagonalD upper lower tm := by
  have h₁ := upper_clock upper lower _ tp hp.2
  have h₂ := lower_clock upper lower _ tm hm.2
  have hx₁ := hp.2
  have hx₂ := hm.2
  unfold X at hx₁ hx₂
  linarith only [h₁,h₂,hx₁,hx₂]

theorem normalized_stripe_exact (upper lower : ℝ → ℝ) (n s tp tm a : ℝ)
    (hp : tp ∈ fiber upper n (s*width n (diagonalC upper lower)))
    (hm : tm ∈ fiber lower n (s*width n (diagonalC upper lower))) :
    (upper tp-lower tm)/a =
      diagonalC upper lower tp/a-diagonalC upper lower tm/a +
        diagonalD upper lower tp/a+diagonalD upper lower tm/a := by
  rw [stripe_exact upper lower n s tp tm hp hm]
  ring

theorem stripe_modulus_error (upper lower : ℝ → ℝ) (n s tp tm a εC εD : ℝ)
    (hp : tp ∈ fiber upper n (s*width n (diagonalC upper lower)))
    (hm : tm ∈ fiber lower n (s*width n (diagonalC upper lower)))
    (hcp : |diagonalC upper lower tp/a-diagonalC upper lower (n*s)/a| ≤ εC)
    (hcm : |diagonalC upper lower tm/a-diagonalC upper lower (n*s)/a| ≤ εC)
    (hdp : |diagonalD upper lower tp/a-diagonalD upper lower (n*s)/a| ≤ εD)
    (hdm : |diagonalD upper lower tm/a-diagonalD upper lower (n*s)/a| ≤ εD) :
    |(upper tp-lower tm)/a-2*(diagonalD upper lower (n*s)/a)| ≤ 2*εC+2*εD := by
  rw [normalized_stripe_exact upper lower n s tp tm a hp hm]
  let cp := diagonalC upper lower tp/a-diagonalC upper lower (n*s)/a
  let cm := diagonalC upper lower tm/a-diagonalC upper lower (n*s)/a
  let dp := diagonalD upper lower tp/a-diagonalD upper lower (n*s)/a
  let dm := diagonalD upper lower tm/a-diagonalD upper lower (n*s)/a
  have he : diagonalC upper lower tp/a-diagonalC upper lower tm/a +
      diagonalD upper lower tp/a+diagonalD upper lower tm/a -
      2*(diagonalD upper lower (n*s)/a) = (cp-cm)+(dp+dm) := by
    unfold cp cm dp dm
    ring
  rw [he]
  calc
    |(cp-cm)+(dp+dm)| ≤ |cp-cm|+|dp+dm| := abs_add_le _ _
    _ ≤ (|cp|+|cm|)+(|dp|+|dm|) := add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ _ := by
      have h := add_le_add (add_le_add hcp hcm) (add_le_add hdp hdm)
      linarith only [h]

theorem uniform_comp_id (f τ : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hgc : ContinuousOn g (Icc 0 1))
    (hf : TendstoUniformlyOn f g atTop (Icc 0 1))
    (hτ : TendstoUniformlyOn τ id atTop (Icc 0 1))
    (hmap : ∀ j, MapsTo (τ j) (Icc 0 1) (Icc 0 1)) :
    TendstoUniformlyOn (fun j s => f j (τ j s)) g atTop (Icc 0 1) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hgc
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff] at hf hτ ⊢
  intro ε he
  have he₂ : 0 < ε/2 := by positivity
  obtain ⟨δ,hδ,hh⟩ := huc (ε/2) he₂
  filter_upwards [hf (ε/2) he₂, hτ δ hδ] with j hj hk s hs
  have ht := hmap j hs
  have h₁ : dist (g s) (g (τ j s)) < ε/2 := hh s hs (τ j s) ht (hk s hs)
  have h₂ := hj (τ j s) ht
  linarith only [dist_triangle (g s) (g (τ j s)) (f j (τ j s)), h₁, h₂]


theorem uniform_stripe_limit
    (upper lower : ℕ → ℝ → ℝ) (n a : ℕ → ℝ) (τp τm : ℕ → ℝ → ℝ)
    (gC gD : ℝ → ℝ)
    (hgc : ContinuousOn gC (Icc 0 1)) (hgd : ContinuousOn gD (Icc 0 1))
    (hc : TendstoUniformlyOn
      (fun j s => diagonalC (upper j) (lower j) (n j*s)/a j) gC atTop (Icc 0 1))
    (hd : TendstoUniformlyOn
      (fun j s => diagonalD (upper j) (lower j) (n j*s)/a j) gD atTop (Icc 0 1))
    (htp : TendstoUniformlyOn τp id atTop (Icc 0 1))
    (htm : TendstoUniformlyOn τm id atTop (Icc 0 1))
    (hmp : ∀ j, MapsTo (τp j) (Icc 0 1) (Icc 0 1))
    (hmm : ∀ j, MapsTo (τm j) (Icc 0 1) (Icc 0 1))
    (hp : ∀ j s, s ∈ Icc 0 1 →
      n j*τp j s ∈ fiber (upper j) (n j) (s*width (n j) (diagonalC (upper j) (lower j))))
    (hm : ∀ j s, s ∈ Icc 0 1 →
      n j*τm j s ∈ fiber (lower j) (n j) (s*width (n j) (diagonalC (upper j) (lower j)))) :
    TendstoUniformlyOn
      (fun j s => (upper j (n j*τp j s)-lower j (n j*τm j s))/a j)
      (fun s => 2*gD s) atTop (Icc 0 1) := by
  have h1 := uniform_comp_id _ _ _ hgc hc htp hmp
  have h2 := uniform_comp_id _ _ _ hgc hc htm hmm
  have h3 := uniform_comp_id _ _ _ hgd hd htp hmp
  have h4 := uniform_comp_id _ _ _ hgd hd htm hmm
  have H := ((h1.sub h2).add h3).add h4
  refine (H.congr_right ?_).congr ?_
  · intro s hs
    change gC s - gC s + gD s + gD s = 2*gD s
    ring
  · exact Eventually.of_forall (fun j s hs =>
      (normalized_stripe_exact (upper j) (lower j) (n j) s (n j*τp j s) (n j*τm j s)
        (a j) (hp j s hs) (hm j s hs)).symm)

#print axioms common_endpoint_width
#print axioms upper_clock
#print axioms lower_clock
#print axioms fiber_nonempty
#print axioms time_identity
#print axioms signed_clock_bound
#print axioms chord_deviation
#print axioms normalized_fiber_bounds
#print axioms stripe_exact
#print axioms normalized_stripe_exact
#print axioms stripe_modulus_error
#print axioms uniform_comp_id
#print axioms uniform_stripe_limit

end StaircaseHorizontal
