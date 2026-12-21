import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

open Real
namespace GomezMemoliCusp

noncomputable def kappa (k : ℝ) := k/(1-k)
noncomputable def radius (h : ℝ) := sqrt (1-h^2)
noncomputable def B (k : ℝ) := 2+2*k
noncomputable def low (k : ℝ) := 2+2*k+4*k^2
noncomputable def high (k : ℝ) := 4-8*k^2/(1-k)
noncomputable def chordSq (h h' c : ℝ) := 2-2*(radius h*radius h'*c+h*h')

theorem kappa_range {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    0<kappa k ∧ kappa k<1/3 := by
  unfold kappa
  have hd : 0<1-k := by linarith
  exact ⟨div_pos hk hd,(div_lt_iff₀ hd).2 (by linarith)⟩

theorem radius_sq {k h : ℝ} (hk : 0≤k) (hk' : k<1) (hh : |h|≤k) :
    (radius h)^2=1-h^2 := by
  unfold radius
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  have hs : h^2 ≤ k^2 := by nlinarith [mul_nonneg (show 0≤k-h by linarith) (show 0≤k+h by linarith)]
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (show 0≤1-k by linarith) (show 0≤1+k by linarith)]

theorem hsq_le {k h : ℝ} (hh : |h|≤k) : h^2≤k^2 := by
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  nlinarith [mul_nonneg (show 0≤k-h by linarith) (show 0≤k+h by linarith)]

theorem radii_lower {k h h' : ℝ} (hk : 0≤k) (hk' : k<1) (hh : |h|≤k) (hh' : |h'|≤k) :
    1-k^2 ≤ radius h*radius h' := by
  have ha : radius k≤radius h := Real.sqrt_le_sqrt (by linarith [hsq_le hh])
  have hb : radius k≤radius h' := Real.sqrt_le_sqrt (by linarith [hsq_le hh'])
  have hc : 0≤radius k := Real.sqrt_nonneg _
  have hd : 0≤radius h := Real.sqrt_nonneg _
  calc
    1-k^2 = radius k*radius k := by
      rw [← pow_two, radius_sq hk hk' (by rw [abs_of_nonneg hk])]
    _ ≤ radius h*radius h' := mul_le_mul ha hb hc hd

theorem radii_upper {k h h' : ℝ} (hk : 0≤k) (hk' : k<1) (hh : |h|≤k) (hh' : |h'|≤k) :
    radius h*radius h' ≤ 1-(h^2+h'^2)/2 := by
  nlinarith only [sq_nonneg (radius h-radius h'),radius_sq hk hk' hh,radius_sq hk hk' hh']

theorem height_prod_amgm (h h' : ℝ) : |h*h'|≤(h^2+h'^2)/2 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (h+h')]
  · nlinarith [sq_nonneg (h-h')]

theorem height_prod_bound {k h h' : ℝ} (hh : |h|≤k) (hh' : |h'|≤k) : |h*h'|≤k^2 := by
  linarith [height_prod_amgm h h',hsq_le hh,hsq_le hh']

theorem kappa_normalize {k : ℝ} (hk : k<1) :
    kappa k*(1-k^2)=k+k^2 := by
  unfold kappa
  field_simp [show 1-k ≠ 0 by linarith]
  ring

theorem cross_planar_dot {k h h' c : ℝ} (hk : 0<k) (hk' : k<1/4) (hh : |h|≤k) (hh' : |h'|≤k)
    (hcross : -k ≤ radius h*radius h'*c+h*h') :
    -kappa k ≤ c := by
  have hr := radii_lower hk.le (by linarith : k<1) hh hh'
  have hrr : 0<radius h*radius h' := by
    have hs : 0<1-k^2 := by nlinarith [mul_pos (show 0<1-k by linarith) (show 0<1+k by linarith)]
    exact hs.trans_le hr
  have hκ := (kappa_range hk hk').1
  have hhprod := (abs_le.mp (height_prod_bound hh hh')).2
  have h1 := mul_le_mul_of_nonneg_left hr hκ.le
  have h2 := kappa_normalize (show k<1 by linarith)
  by_contra! hbad
  have h3 := mul_lt_mul_of_pos_left hbad hrr
  rw [mul_neg] at h3
  rw [mul_comm (radius h*radius h') (kappa k)] at h3
  linarith only [h3,h1,h2,hcross,hhprod]

theorem low_dot_bound {k h h' c : ℝ} (hk : 0<k) (hk' : k<1/4) (hh : |h|≤k) (hh' : |h'|≤k)
    (hc : -kappa k ≤ c) : chordSq h h' c≤low k := by
  have hκ := kappa_range hk hk'
  have hr := radii_upper hk.le (by linarith : k<1) hh hh'
  have hs : (h^2+h'^2)/2≤k^2 := by linarith [hsq_le hh,hsq_le hh']
  have h0 : 0≤radius h*radius h' := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hc h0
  rw [mul_neg, mul_comm (radius h*radius h') (kappa k)] at h1
  have h2 := mul_le_mul_of_nonneg_left hr hκ.1.le
  have h3 := mul_le_mul_of_nonneg_left hs (show 0≤1-kappa k by linarith [hκ.2])
  have h4 := (abs_le.mp (height_prod_amgm h h')).1
  have hl : kappa k+(1-kappa k)*k^2 = k+2*k^2 := by
    have hn := kappa_normalize (show k<1 by linarith)
    linarith
  unfold chordSq low
  linarith only [h1,h2,h3,h4,hl]

theorem high_dot_scalar {k : ℝ} (hk' : k<1) :
    (2*(kappa k)^2-1)*(1-k^2)+k^2 = -1+4*k^2/(1-k) := by
  unfold kappa
  field_simp [show 1-k ≠ 0 by linarith]
  ring

theorem high_dot_bound {k h h' c : ℝ} (hk : 0<k) (hk' : k<1/4) (hh : |h|≤k) (hh' : |h'|≤k)
    (hc : c≤2*(kappa k)^2-1) : high k≤chordSq h h' c := by
  have hκ := kappa_range hk hk'
  have hκ2 : 2*(kappa k)^2-1 ≤ 0 := by
    nlinarith [mul_nonneg hκ.1.le (show 0≤1/3-kappa k by linarith [hκ.2])]
  have hr := radii_lower hk.le (by linarith : k<1) hh hh'
  have h0 : 0≤radius h*radius h' := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hc h0
  have h2 := mul_le_mul_of_nonpos_right hr hκ2
  have h3 := (abs_le.mp (height_prod_bound hh hh')).2
  calc
    high k = 2-2*((1-k^2)*(2*(kappa k)^2-1)+k^2) := by
      rw [mul_comm (1-k^2), high_dot_scalar (show k<1 by linarith)]
      unfold high
      ring
    _ ≤ chordSq h h' c := by
      unfold chordSq
      linarith only [h1,h2,h3]

theorem high_in_birth {k : ℝ} (hk : k<1) : high k=4*B k*(3-B k)/(4-B k) := by
  unfold high B
  have h1 : 1-k ≠ 0 := by linarith
  have h2 : 4-(2+2*k) ≠ 0 := by linarith
  field_simp [h1,h2]
  ring

theorem separated_cutoff {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    B k<low k ∧ low k<4*B k/3 ∧ 4*B k/3<high k := by
  have hL : low k<4*B k/3 := by
    unfold low B
    nlinarith [mul_pos hk (show 0<1/4-k by linarith)]
  have hH : 4*B k/3<high k := by
    have hid : high k-4*B k/3 = ((4/3)*(1+k)*(1-4*k))/(1-k) := by
      unfold high B
      field_simp [show 1-k≠0 by linarith]
      ring
    have hp : 0<((4/3)*(1+k)*(1-4*k))/(1-k) := by
      exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
    rw [← hid] at hp
    linarith
  exact ⟨by unfold B low; nlinarith [sq_pos_of_pos hk],hL,hH⟩

theorem scalar_dichotomy {k h₁ h₂ h₃ h₄ c₁ c₂ : ℝ} (hk : 0<k) (hk' : k<1/4)
    (h1 : |h₁|≤k) (h2 : |h₂|≤k) (h3 : |h₃|≤k) (h4 : |h₄|≤k)
    (hangle : (-kappa k≤c₁ ∨ -kappa k≤c₂) ∨
      (c₁≤2*(kappa k)^2-1 ∧ c₂≤2*(kappa k)^2-1)) :
    min (chordSq h₁ h₂ c₁) (chordSq h₃ h₄ c₂)≤low k ∨
      high k≤min (chordSq h₁ h₂ c₁) (chordSq h₃ h₄ c₂) := by
  rcases hangle with (hc|hc)|⟨hc,hd⟩
  · exact Or.inl ((min_le_left ..).trans (low_dot_bound hk hk' h1 h2 hc))
  · exact Or.inl ((min_le_right ..).trans (low_dot_bound hk hk' h3 h4 hc))
  · exact Or.inr (le_min (high_dot_bound hk hk' h1 h2 hc) (high_dot_bound hk hk' h3 h4 hd))

theorem radius_at_pm {k : ℝ} (hk : 0≤k) (hk' : k<1) :
    radius k*radius (-k)=1-k^2 ∧ radius k*radius k=1-k^2 ∧
      radius (-k)*radius (-k)=1-k^2 := by
  have h : radius (-k)=radius k := by simp [radius]
  have hs := radius_sq hk hk' (show |k|≤k by rw [abs_of_nonneg hk])
  rw [h, ← pow_two, hs]
  exact ⟨rfl,rfl,rfl⟩

theorem low_sharp_formula {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    chordSq k (-k) (-kappa k)=low k := by
  unfold chordSq low
  rw [(radius_at_pm hk.le (by linarith)).1]
  have hn := kappa_normalize (show k<1 by linarith)
  linarith

theorem high_sharp_formula {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    chordSq k k (2*(kappa k)^2-1)=high k ∧
    chordSq (-k) (-k) (2*(kappa k)^2-1)=high k := by
  obtain ⟨_,ha,hb⟩ := radius_at_pm hk.le (by linarith : k<1)
  unfold chordSq high
  rw [ha,hb, show k*k=k^2 by ring, show -k * -k=k^2 by ring,
    mul_comm (1-k^2), high_dot_scalar (show k<1 by linarith)]
  constructor <;> ring

theorem beta_cosine {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    let β := Real.arccos (-kappa k)
    Real.cos β = -kappa k ∧ Real.cos (2*Real.pi-2*β) = 2*(kappa k)^2-1 := by
  let β := Real.arccos (-kappa k)
  have hκ := kappa_range hk hk'
  have hβ : Real.cos β = -kappa k := Real.cos_arccos (by linarith [hκ.2]) (by linarith [hκ.1])
  refine ⟨hβ,?_⟩
  change Real.cos (2*Real.pi-2*β) = _
  rw [show 2*Real.pi-2*β = -(2*β)+2*Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_neg, Real.cos_two_mul, hβ]
  ring

theorem beta_angle_range {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    let β := Real.arccos (-kappa k)
    Real.pi/2<β ∧ β<2*Real.pi/3 := by
  have hκ := kappa_range hk hk'
  change Real.pi/2<Real.arccos (-kappa k) ∧ Real.arccos (-kappa k)<2*Real.pi/3
  constructor
  · rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by linarith [hκ.2]) (by linarith [hκ.1]) (by norm_num)
  · have he : Real.arccos (-1/2)=2*Real.pi/3 := by
      have hc : Real.cos (2*Real.pi/3)=-1/2 := by
        rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
        ring
      rw [← hc, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← he]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith [hκ.2]) (by linarith [hκ.1])

theorem planar_dot_of_angles {k θ : ℝ} (hk : 0<k) (hk' : k<1/4)
    (hθ0 : 0≤θ) (hθπ : θ≤Real.pi) :
    let β := Real.arccos (-kappa k)
    (θ≤β → -kappa k≤Real.cos θ) ∧
      (2*Real.pi-2*β≤θ → Real.cos θ≤2*(kappa k)^2-1) := by
  let β := Real.arccos (-kappa k)
  obtain ⟨hβ0,hβ1⟩ := beta_angle_range hk hk'
  obtain ⟨hcos,hcos'⟩ := beta_cosine hk hk'
  constructor
  · intro hθ
    rw [← hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ
  · intro hθ
    rw [← hcos']
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθπ hθ

def arcNear (P β x y : ℝ) : Prop := |x-y|≤β ∨ 2*P-β≤|x-y|

theorem midpoint_arc_only {P β θ x : ℝ} (hβ : β<P) (hβθ : β<θ) (hθ : θ≤P)
    (hshort : θ<2*P-2*β) (hx : 0≤x) (hx' : x≤2*P)
    (h0 : arcNear P β x 0) (ht : arcNear P β x θ) :
    θ-β≤x ∧ x≤β := by
  unfold arcNear at h0 ht
  rw [sub_zero,abs_of_nonneg hx] at h0
  rcases h0 with hl|hr
  · rw [abs_of_nonpos (show x-θ≤0 by linarith)] at ht
    rcases ht with hs|hs <;> constructor <;> linarith
  · rw [abs_of_nonneg (show 0≤x-θ by linarith)] at ht
    rcases ht with hs|hs <;> constructor <;> linarith

theorem second_pair_close_if_first_in_gap {P β θ x y : ℝ}
    (hβ : β<P) (hβθ : β<θ) (hθ : θ≤P) (hshort : θ<2*P-2*β)
    (hx : 0≤x) (hx' : x≤2*P) (hy : 0≤y) (hy' : y≤2*P)
    (hx0 : arcNear P β x 0) (hxt : arcNear P β x θ)
    (hy0 : arcNear P β y 0) (hyt : arcNear P β y θ) :
    |x-y|≤2*β-θ ∧ |x-y|<β := by
  obtain ⟨hxl,hxu⟩ := midpoint_arc_only hβ hβθ hθ hshort hx hx' hx0 hxt
  obtain ⟨hyl,hyu⟩ := midpoint_arc_only hβ hβθ hθ hshort hy hy' hy0 hyt
  have hh : |x-y|≤2*β-θ := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨hh, hh.trans_lt (by linarith)⟩

theorem corrected_high_azimuths {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    let β := Real.arccos (-kappa k)
    let a := Real.pi-β
    let a' := -(Real.pi-β)
    let b := Real.pi
    let b' := 2*β-Real.pi
    Real.cos (a-b) = -kappa k ∧ Real.cos (a'-b) = -kappa k ∧
      -kappa k ≤ Real.cos (a-b') ∧ Real.cos (a'-b') = -kappa k ∧
      Real.cos (a-a') = 2*(kappa k)^2-1 ∧ Real.cos (b-b') = 2*(kappa k)^2-1 := by
  let β := Real.arccos (-kappa k)
  obtain ⟨hβ0,hβ1⟩ := beta_angle_range hk hk'
  obtain ⟨hcos,hcos'⟩ := beta_cosine hk hk'
  dsimp only
  change Real.cos (Real.pi-β-Real.pi) = _ ∧
    Real.cos (-(Real.pi-β)-Real.pi) = _ ∧
    _ ≤ Real.cos (Real.pi-β-(2*β-Real.pi)) ∧
    Real.cos (-(Real.pi-β)-(2*β-Real.pi)) = _ ∧
    Real.cos (Real.pi-β-(-(Real.pi-β))) = _ ∧
    Real.cos (Real.pi-(2*β-Real.pi)) = _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rwa [show Real.pi-β-Real.pi = -β by ring, Real.cos_neg]
  · rwa [show -(Real.pi-β)-Real.pi = β-2*Real.pi by ring, Real.cos_sub_two_pi]
  · rw [← hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  · rwa [show -(Real.pi-β)-(2*β-Real.pi) = -β by ring,Real.cos_neg]
  · rwa [show Real.pi-β-(-(Real.pi-β)) = 2*Real.pi-2*β by ring]
  · rwa [show Real.pi-(2*β-Real.pi) = 2*Real.pi-2*β by ring]

theorem equal_height_cross_boundary {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    chordSq k k (-kappa k)=B k := by
  have hr := (radius_at_pm hk.le (by linarith : k<1)).2.1
  have hn := kappa_normalize (show k<1 by linarith)
  unfold chordSq B
  rw [hr, mul_neg, mul_comm (1-k^2) (kappa k), hn]
  ring

theorem mixed_height_cross_fails {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    B k < chordSq k (-k) (-kappa k) := by
  exact (separated_cutoff hk hk').1.trans_eq (low_sharp_formula hk hk').symm

theorem corrected_high_scalar_witness {k : ℝ} (hk : 0<k) (hk' : k<1/4) :
    let β := Real.arccos (-kappa k)
    let a := Real.pi-β
    let a' := -(Real.pi-β)
    let b := Real.pi
    let b' := 2*β-Real.pi
    chordSq k k (Real.cos (a-b)) = B k ∧ chordSq k k (Real.cos (a'-b)) = B k ∧
      chordSq k k (Real.cos (a-b')) ≤ B k ∧ chordSq k k (Real.cos (a'-b')) = B k ∧
      chordSq k k (Real.cos (a-a')) = high k ∧ chordSq k k (Real.cos (b-b')) = high k := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := corrected_high_azimuths hk hk'
  have hB := equal_height_cross_boundary hk hk'
  have hH := (high_sharp_formula hk hk').1
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [ha,hB]
  · rw [hb,hB]
  · rw [← hB]
    unfold chordSq
    have hp : 0≤radius k*radius k := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hg := mul_le_mul_of_nonneg_left hc hp
    linarith only [hg]
  · rw [hd,hB]
  · rw [he,hH]
  · rw [hf,hH]

theorem pole_chords (k c : ℝ) :
    chordSq 1 k c = 2-2*k ∧ chordSq (-1) k c = B k ∧ chordSq 1 (-1) c = 4 := by
  norm_num [chordSq, radius, B]

theorem spherical_coordinate_chord {k h h' a b : ℝ} (hk : 0≤k) (hk' : k<1)
    (hh : |h|≤k) (hh' : |h'|≤k) :
    (radius h*Real.cos a-radius h'*Real.cos b)^2+
    (radius h*Real.sin a-radius h'*Real.sin b)^2+(h-h')^2 =
    chordSq h h' (Real.cos (a-b)) := by
  have hs := radius_sq hk hk' hh
  have hs' := radius_sq hk hk' hh'
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  unfold chordSq
  rw [Real.cos_sub]
  linear_combination (radius h)^2 * ha + (radius h')^2 * hb + hs + hs'

#print axioms spherical_coordinate_chord
#print axioms corrected_high_azimuths
#print axioms equal_height_cross_boundary
#print axioms mixed_height_cross_fails
#print axioms corrected_high_scalar_witness
#print axioms pole_chords
#print axioms beta_angle_range
#print axioms planar_dot_of_angles
#print axioms midpoint_arc_only
#print axioms second_pair_close_if_first_in_gap
#print axioms kappa_range
#print axioms radius_sq
#print axioms radii_lower
#print axioms radii_upper
#print axioms cross_planar_dot
#print axioms low_dot_bound
#print axioms high_dot_bound
#print axioms high_in_birth
#print axioms separated_cutoff
#print axioms scalar_dichotomy
#print axioms low_sharp_formula
#print axioms high_sharp_formula
#print axioms beta_cosine
end GomezMemoliCusp
