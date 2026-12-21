import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
namespace BesselPhase
open Set
noncomputable section
def coeff (g a q x : ℝ) := g*x+2*a-q
def T (g a q : ℝ) (W : ℝ → ℝ) (x : ℝ) :=
  1-g+(g*(W x-x)+q-2*a)/W x
def J (g a q : ℝ) (W V : ℝ → ℝ) (x : ℝ) :=
  coeff g a q x * V x - g * W x
def H (D N S : ℝ → ℝ) (x : ℝ) := D x - S x * N x

theorem t_derivative (g a q x : ℝ) (W V : ℝ → ℝ)
    (hw : HasDerivAt W (V x) x) (hn : W x ≠ 0) :
    HasDerivAt (T g a q W) (J g a q W V x / (W x)^2) x := by
  have hg := (hasDerivAt_const x g).mul (hw.sub (hasDerivAt_id x))
  have h := (hasDerivAt_const x (1-g)).add
    (((hg.add (hasDerivAt_const x q)).sub (hasDerivAt_const x (2*a))).div hw hn)
  convert h using 1
  dsimp [J, coeff, id]
  ring

theorem j_derivative (g a q x z : ℝ) (W V : ℝ → ℝ)
    (hw : HasDerivAt W (V x) x) (hv : HasDerivAt V z x) :
    HasDerivAt (J g a q W V) (coeff g a q x * z) x := by
  have hh := (((hasDerivAt_const x g).mul (hasDerivAt_id x)).add
    (hasDerivAt_const x (2*a))).sub (hasDerivAt_const x q)
  have h := (hh.mul hv).sub ((hasDerivAt_const x g).mul hw)
  convert h using 1
  simp [J, coeff, id]

theorem h_derivative (D N S : ℝ → ℝ) (x dn ds : ℝ)
    (hd : HasDerivAt D (S x*dn) x) (hn : HasDerivAt N dn x)
    (hs : HasDerivAt S ds x) :
    HasDerivAt (H D N S) (-ds * N x) x := by
  convert hd.sub (hs.mul hn) using 1
  ring

theorem r_derivative (D N S : ℝ → ℝ) (x dn : ℝ)
    (hd : HasDerivAt D (S x*dn) x) (hn : HasDerivAt N dn x)
    (hz : D x ≠ 0) :
    HasDerivAt (fun y => N y / D y) (dn * H D N S x / D x^2) x := by
  convert hn.div hd hz using 1
  · dsimp [H]
    congr 1
    ring

theorem first_contact_gap (a x : ℝ) (hx : x ≠ 0) :
    (1-(1+a/x)^2+2*a*(1+a/x)/x)-(-a/x^2)=a*(a+1)/x^2 := by
  field_simp
  ring

theorem sharp_threshold_margin (g a q W x : ℝ)
    (hx : 0<x) (hg : 0<g) (hb : a<W-x) (hq : a*(2-g)≤q) :
    0 < (g*(W-x)+q-2*a)/x := by
  apply div_pos _ hx
  linarith [mul_lt_mul_of_pos_left hb hg]

theorem j_pos_deriv (g a q x z : ℝ) (W V : ℝ → ℝ)
    (hw : HasDerivAt W (V x) x) (hv : HasDerivAt V z x)
    (hg : 0<g) (hx : 0<x) (hq : q≤2*a) (hz : 0<z) :
    0 < deriv (J g a q W V) x := by
  rw [(j_derivative g a q x z W V hw hv).deriv]
  exact mul_pos (by dsimp [coeff]; linarith [mul_pos hg hx]) hz

theorem j_increasing (g a q : ℝ) (W V Z : ℝ → ℝ)
    (hw : ∀ x>0, HasDerivAt W (V x) x)
    (hv : ∀ x>0, HasDerivAt V (Z x) x)
    (hz : ∀ x>0, 0< Z x) (hg : 0<g) (hq : q≤2*a) :
    StrictMonoOn (J g a q W V) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun x hx => (j_derivative g a q x (Z x) W V (hw x hx) (hv x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact j_pos_deriv g a q x (Z x) W V (hw x hx) (hv x hx) hg hx hq (hz x hx)

theorem unique_zero_increasing (f : ℝ → ℝ) (u v : ℝ)
    (hu : 0<u) (huv : u≤v) (hu' : f u<0) (hv' : 0<f v)
    (hc : ContinuousOn f (Ioi 0)) (hm : StrictMonoOn f (Ioi 0)) :
    ∃! c, 0<c ∧ f c=0 := by
  obtain ⟨c, hc', hcz⟩ := intermediate_value_Icc huv
    (hc.mono (fun y hy => lt_of_lt_of_le hu hy.1)) (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨hu'.le,hv'.le⟩)
  have hp : 0<c := lt_of_lt_of_le hu hc'.1
  refine ⟨c, ⟨hp,hcz⟩, ?_⟩
  intro x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (hm hx.1 hp hlt)) (hx.2.trans hcz.symm)
  · exact (ne_of_lt (hm hp hx.1 hgt)) (hcz.trans hx.2.symm)

theorem j_subcritical_turn (g a q : ℝ) (W V Z : ℝ → ℝ)
    (hw : ∀ x>0, HasDerivAt W (V x) x)
    (hv : ∀ x>0, HasDerivAt V (Z x) x)
    (hz : ∀ x>0, 0<Z x) (ha : 0≤a) (hg : 0<g) (hq : q<a*(2-g))
    (u v : ℝ) (hu : 0<u) (huv : u≤v)
    (hleft : J g a q W V u < 0) (hright : 0 < J g a q W V v) :
    ∃ c>0, J g a q W V c=0 ∧
      (∀ x, 0<x → x<c → J g a q W V x<0) ∧
      (∀ x, c<x → 0<J g a q W V x) := by
  have hq' : q≤2*a := by nlinarith [mul_nonneg ha hg.le]
  have hc : ContinuousOn (J g a q W V) (Ioi 0) :=
    fun x hx => (j_derivative g a q x (Z x) W V (hw x hx) (hv x hx)).continuousAt.continuousWithinAt
  have hm := j_increasing g a q W V Z hw hv hz hg hq'
  obtain ⟨c, ⟨hc', hzero⟩, _⟩ :=
    unique_zero_increasing (J g a q W V) u v hu huv hleft hright hc hm
  refine ⟨c,hc', hzero, ?_, ?_⟩
  · intro x hx hlt
    simpa [hzero] using hm hx hc' hlt
  · intro x hlt
    have hx : 0<x := hc'.trans hlt
    simpa [hzero] using hm hc' hx hlt

theorem quotient_increases_where_J_neg (g a q : ℝ)
    (W V D N : ℝ → ℝ) (dn : ℝ → ℝ)
    (hw : ∀ x>0, HasDerivAt W (V x) x) (hw' : ∀ x>0, W x≠0)
    (hN : ∀ x>0, 0<N x) (hdn : ∀ x>0, 0<dn x)
    (hn : ∀ x>0, HasDerivAt N (dn x) x) (hD : ∀ x>0, D x≠0)
    (hd : ∀ x>0, HasDerivAt D (T g a q W x * dn x) x)
    (hj : ∀ x>0, J g a q W V x<0)
    (hstart : ∀ x>0, ∃ u∈Ioo 0 x, 0≤H D N (T g a q W) u) :
    StrictMonoOn (fun x => N x/D x) (Ioi 0) := by
  have hHm : StrictMonoOn (H D N (T g a q W)) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun x hx => (h_derivative D N (T g a q W) x (dn x) _
        (hd x hx) (hn x hx) (t_derivative g a q x W V (hw x hx) (hw' x hx))).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(h_derivative D N (T g a q W) x (dn x) _
        (hd x hx) (hn x hx) (t_derivative g a q x W V (hw x hx) (hw' x hx))).deriv]
      exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (hj x hx)
        (sq_pos_of_ne_zero (hw' x hx)))) (hN x hx)
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (r_derivative D N (T g a q W) x (dn x)
        (hd x hx) (hn x hx) (hD x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    obtain ⟨u,hu,huH⟩ := hstart x hx
    have Hpos := lt_of_le_of_lt huH (hHm hu.1 hx hu.2)
    rw [(r_derivative D N (T g a q W) x (dn x) (hd x hx) (hn x hx) (hD x hx)).deriv]
    exact div_pos (mul_pos (hdn x hx) Hpos) (sq_pos_of_ne_zero (hD x hx))

open Filter Topology

theorem j_plateau_neg (g a q : ℝ) (W V Z : ℝ → ℝ)
    (hw : ∀ x>0, HasDerivAt W (V x) x)
    (hv : ∀ x>0, HasDerivAt V (Z x) x)
    (hz : ∀ x>0, 0<Z x) (hg : 0<g) (hq : a*(2-g)≤q)
    (hleft : ∀ x>0, ∃ u∈Ioo 0 x, J g a q W V u<0)
    (hlim : Tendsto (J g a q W V) atTop (𝓝 (a*(2-g)-q)))
    (x : ℝ) (hx : 0<x) : J g a q W V x<0 := by
  let f := J g a q W V
  have hf (z : ℝ) (hp : 0<z) :
      HasDerivAt f (coeff g a q z * Z z) z :=
    j_derivative g a q z (Z z) W V (hw z hp) (hv z hp)
  by_cases Hx : coeff g a q x ≤ 0
  · obtain ⟨u,hu,huJ⟩ := hleft x hx
    have hm : StrictAntiOn f (Icc u x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact fun z hz' => (hf z (hu.1.trans_le hz'.1)).continuousAt.continuousWithinAt
      · intro z hz'
        rw [interior_Icc] at hz'
        have hp : 0<z := hu.1.trans hz'.1
        rw [(hf z hp).deriv]
        apply mul_neg_of_neg_of_pos _ (hz z hp)
        dsimp [coeff] at *
        linarith [mul_lt_mul_of_pos_left hz'.2 hg]
    exact (hm (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le) hu.2).trans huJ
  · have Hx' : 0<coeff g a q x := lt_of_not_ge Hx
    have hm : StrictMonoOn f (Ici x) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · exact fun z hz' => (hf z (hx.trans_le hz')).continuousAt.continuousWithinAt
      · intro z hz'
        rw [interior_Ici] at hz'
        have hp : 0<z := hx.trans hz'
        rw [(hf z hp).deriv]
        apply mul_pos _ (hz z hp)
        dsimp [coeff] at *
        linarith [mul_lt_mul_of_pos_left hz' hg]
    have hxy : x<x+1 := by linarith
    have hlt := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxy.le) hxy
    have hle : f (x+1) ≤ a*(2-g)-q := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (x+1)] with y hy
      exact hm.monotoneOn (mem_Ici.mpr hxy.le) (mem_Ici.mpr (hxy.le.trans hy)) hy
    change f x<0
    exact hlt.trans_le (hle.trans (sub_nonpos.mpr hq))

theorem j_infinity_from_ratio (g a q : ℝ) (W V : ℝ → ℝ)
    (hw : Tendsto (fun x => W x-x) atTop (𝓝 a))
    (hv : Tendsto V atTop (𝓝 1))
    (hscaled : Tendsto (fun x => x*(V x-1)) atTop (𝓝 0)) :
    Tendsto (J g a q W V) atTop (𝓝 (a*(2-g)-q)) := by
  have hg : Tendsto (fun _ : ℝ => g) atTop (𝓝 g) := tendsto_const_nhds
  have hc : Tendsto (fun _ : ℝ => 2*a-q) atTop (𝓝 (2*a-q)) := tendsto_const_nhds
  have h := (hg.mul (hscaled.sub hw)).add (hc.mul hv)
  convert h using 1
  · funext x
    dsimp [J, coeff]
    ring
  · ring

theorem quotient_unique_turn_of_J_turn (g a q c v : ℝ)
    (W V D N : ℝ → ℝ) (dn : ℝ → ℝ)
    (hw : ∀ x>0, HasDerivAt W (V x) x) (hw' : ∀ x>0, W x≠0)
    (hN : ∀ x>0, 0<N x) (hdn : ∀ x>0, 0<dn x)
    (hn : ∀ x>0, HasDerivAt N (dn x) x) (hD : ∀ x>0, D x≠0)
    (hd : ∀ x>0, HasDerivAt D (T g a q W x*dn x) x)
    (hc : 0<c) (hv : c<v)
    (hjL : ∀ x∈Ioo 0 c, J g a q W V x<0)
    (hjR : ∀ x>c, 0<J g a q W V x)
    (hstart : ∀ x>0, ∃ u∈Ioo 0 x, 0≤H D N (T g a q W) u)
    (htail : H D N (T g a q W) v<0) :
    ∃ m>c, (∀ x>0, deriv (fun y => N y/D y) x=0 ↔ x=m) ∧
      StrictMonoOn (fun y => N y/D y) (Ioc 0 m) ∧
      StrictAntiOn (fun y => N y/D y) (Ici m) := by
  let S := T g a q W
  let F := H D N S
  let R := fun y => N y / D y
  have hHd (x : ℝ) (hx : 0<x) :
      HasDerivAt F (-(J g a q W V x / (W x)^2)*N x) x :=
    h_derivative D N S x (dn x) _ (hd x hx) (hn x hx)
      (t_derivative g a q x W V (hw x hx) (hw' x hx))
  have hRd (x : ℝ) (hx : 0<x) :
      HasDerivAt R (dn x*F x/(D x)^2) x :=
    r_derivative D N S x (dn x) (hd x hx) (hn x hx) (hD x hx)
  have hinc : StrictMonoOn F (Ioc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun x hx => (hHd x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hHd x hx.1).deriv]
      exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (hjL x hx)
        (sq_pos_of_ne_zero (hw' x hx.1)))) (hN x hx.1)
  have hdec : StrictAntiOn F (Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun x hx => (hHd x (hc.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hp : 0<x := hc.trans hx
      rw [(hHd x hp).deriv]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (hjR x hx)
        (sq_pos_of_ne_zero (hw' x hp)))) (hN x hp)
  have hL (x : ℝ) (hx : x ∈ Ioc 0 c) : 0<F x := by
    obtain ⟨u,hu,hFu⟩ := hstart x hx.1
    exact lt_of_le_of_lt hFu (hinc ⟨hu.1, hu.2.le.trans hx.2⟩ hx hu.2)
  have hFc : 0<F c := hL c ⟨hc, le_rfl⟩
  have hcontin : ContinuousOn F (Icc c v) :=
    fun x hx => (hHd x (hc.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hm0⟩ := intermediate_value_Icc' hv.le hcontin
    (show (0:ℝ) ∈ Icc (F v) (F c) from ⟨htail.le,hFc.le⟩)
  have hcm : c<m := lt_of_le_of_ne hm.1 (by intro e; rw [← e] at hm0; linarith)
  have hpos (x : ℝ) (hx : 0<x) (hxm : x<m) : 0<F x := by
    by_cases hxc : x≤c
    · exact hL x ⟨hx,hxc⟩
    · rw [← hm0]
      exact hdec (mem_Ici.mpr (le_of_not_ge hxc)) (mem_Ici.mpr hcm.le) hxm
  have hneg (x : ℝ) (hxm : m<x) : F x<0 := by
    rw [← hm0]
    exact hdec (mem_Ici.mpr hcm.le) (mem_Ici.mpr (hcm.trans hxm).le) hxm
  refine ⟨m,hcm,?_,?_,?_⟩
  · intro x hx
    rw [(hRd x hx).deriv]
    rcases lt_trichotomy x m with hlt | heq | hgt
    · simp [hlt.ne, (div_pos (mul_pos (hdn x hx) (hpos x hx hlt))
        (sq_pos_of_ne_zero (hD x hx))).ne']
    · simp [heq, hm0]
    · simp [hgt.ne', (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hdn x hx) (hneg x hgt))
        (sq_pos_of_ne_zero (hD x hx))).ne]
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun x hx => (hRd x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hRd x hx.1).deriv]
      exact div_pos (mul_pos (hdn x hx.1) (hpos x hx.1 hx.2))
        (sq_pos_of_ne_zero (hD x hx.1))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun x hx => (hRd x ((hc.trans hcm).trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hp : 0<x := (hc.trans hcm).trans hx
      rw [(hRd x hp).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hdn x hp) (hneg x hx))
        (sq_pos_of_ne_zero (hD x hp))

end
end BesselPhase
#print axioms BesselPhase.t_derivative
#print axioms BesselPhase.j_derivative
#print axioms BesselPhase.h_derivative
#print axioms BesselPhase.r_derivative
#print axioms BesselPhase.first_contact_gap
#print axioms BesselPhase.sharp_threshold_margin
#print axioms BesselPhase.j_pos_deriv
#print axioms BesselPhase.j_increasing
#print axioms BesselPhase.unique_zero_increasing
#print axioms BesselPhase.j_subcritical_turn
#print axioms BesselPhase.quotient_increases_where_J_neg
#print axioms BesselPhase.j_plateau_neg
#print axioms BesselPhase.j_infinity_from_ratio
#print axioms BesselPhase.quotient_unique_turn_of_J_turn
