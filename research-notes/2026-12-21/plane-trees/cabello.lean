import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace ConvexArcBistarScalar
noncomputable section

def wl (L R : ℝ) : ℝ := (2/3)*R/(L+R)
def wr (L R : ℝ) : ℝ := (2/3)*L/(L+R)
def mix (L R p q r s : ℝ) : ℝ := wl L R*p+wr L R*q+(1/6)*r+(1/6)*s

def coverLeft (L R j : ℝ) : ℝ :=
  if j ≤ L+1 then j+R else (L+R+2)-j
def coverRight (L R j : ℝ) : ℝ :=
  if j < L+1 then j else L+(L+R+2)-j
def envelope (L R j : ℝ) : ℝ :=
  if j < L+1 then j+R else if j=L+1 then L+R+1 else L+(L+R+2)-j

theorem weights_total (L R : ℝ) (h : 0 < L+R) :
    wl L R+wr L R+(1/6:ℝ)+1/6=1 := by
  unfold wl wr
  field_simp
  ring

theorem cover_mix_left (L R j : ℝ) (h : 0 < L+R) (hj : j<L+1) :
    mix L R (coverLeft L R j) (coverRight L R j) ((L+R+2)-j) j -
      (2/3)*envelope L R j = 1/3 + (L-R)^2/(6*(L+R)) := by
  simp only [mix,coverLeft,coverRight,envelope,if_pos hj,if_pos hj.le,wl,wr]
  field_simp
  ring

theorem cover_mix_right (L R j : ℝ) (h : 0 < L+R) (hj : L+1<j) :
    mix L R (coverLeft L R j) (coverRight L R j) ((L+R+2)-j) j -
      (2/3)*envelope L R j = 1/3 + (L-R)^2/(6*(L+R)) := by
  simp only [mix,coverLeft,coverRight,envelope,if_neg (not_le.mpr hj),if_neg (not_lt.mpr hj.le),
    if_neg hj.ne',wl,wr]
  field_simp
  ring

theorem cover_mix_center (L R : ℝ) (h : 0 < L+R) :
    mix L R (coverLeft L R (L+1)) (coverRight L R (L+1)) ((L+R+2)-(L+1)) (L+1) -
      (2/3)*envelope L R (L+1) = (L+R+2)/6 := by
  simp only [mix,coverLeft,coverRight,envelope,if_pos (le_refl _),if_neg (lt_irrefl _),
    if_pos rfl,wl,wr]
  field_simp
  ring

theorem cover_mix_improved (L R j c : ℝ) (h : 0 < L+R) (hc : c ≤ envelope L R j) :
    (2/3)*c+1/3 ≤
      mix L R (coverLeft L R j) (coverRight L R j) ((L+R+2)-j) j := by
  have hsq : 0 ≤ (L-R)^2/(6*(L+R)) := by positivity
  rcases lt_trichotomy j (L+1) with hlt|heq|hgt
  · linarith only [cover_mix_left L R j h hlt,hsq,hc]
  · subst j
    linarith only [cover_mix_center L R h,h,hc]
  · linarith only [cover_mix_right L R j h hgt,hsq,hc]

theorem mix_le_best (L R p q r s : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (h : 0 < L+R) :
    mix L R p q r s ≤ max (max p q) (max r s) := by
  let t := max (max p q) (max r s)
  have hl : 0 ≤ wl L R := by unfold wl; positivity
  have hr : 0 ≤ wr L R := by unfold wr; positivity
  have h1 : p ≤ t := (le_max_left p q).trans (le_max_left _ _)
  have h2 : q ≤ t := (le_max_right p q).trans (le_max_left _ _)
  have h3 : r ≤ t := (le_max_left r s).trans (le_max_right _ _)
  have h4 : s ≤ t := (le_max_right r s).trans (le_max_right _ _)
  calc
    mix L R p q r s ≤ mix L R t t t t := by
      unfold mix
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hl)
        (mul_le_mul_of_nonneg_left h2 hr)) (mul_le_mul_of_nonneg_left h3 (by norm_num)))
        (mul_le_mul_of_nonneg_left h4 (by norm_num))
    _ = t := by
      unfold mix
      linear_combination t*(weights_total L R h)

def weighted {ι : Type*} (S : Finset ι) (g f : ι → ℝ) : ℝ := ∑ i ∈ S,g i*f i

theorem finite_improved_weighted_bound {ι : Type*} (S : Finset ι) (L R : ℝ)
    (j c g : ι → ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (h : 0 < L+R)
    (hg : ∀ i ∈ S, 0 ≤ g i) (hc : ∀ i ∈ S, c i ≤ envelope L R (j i)) :
    (2/3)*weighted S g c + (1/3)*(∑ i ∈ S,g i) ≤
      max (max (weighted S g (fun i => coverLeft L R (j i)))
               (weighted S g (fun i => coverRight L R (j i))))
          (max (weighted S g (fun i => (L+R+2)-j i)) (weighted S g j)) := by
  apply le_trans _ (mix_le_best L R _ _ _ _ hL hR h)
  calc
    _ = ∑ i ∈ S, g i*((2/3)*c i+1/3) := by
      simp only [weighted, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ S, g i*
        mix L R (coverLeft L R (j i)) (coverRight L R (j i)) ((L+R+2)-j i) (j i) := by
      exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (cover_mix_improved L R (j i) (c i) h (hc i hi)) (hg i hi))
    _ = _ := by
      simp only [mix,weighted,Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem euclidean_chord_bound (x y M : ℝ) (hx : 0 ≤ x) (hy : |y| ≤ M*x) :
    x ≤ Real.sqrt (x^2+y^2) ∧ Real.sqrt (x^2+y^2) ≤ Real.sqrt (1+M^2)*x := by
  have hMx : 0 ≤ M*x := (abs_nonneg y).trans hy
  have hY := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at hY
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg y])
  · apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [hY]

theorem slope_two_thirds_constant :
    (2:ℝ)/(3*Real.sqrt (1+(2/3:ℝ)^2)) = 2/Real.sqrt 13 := by
  have h : Real.sqrt (1+(2/3:ℝ)^2)=Real.sqrt 13/3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    simp only [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
    norm_num
  rw [h]
  ring


def slabTail (x : ℝ) : ℝ :=
  (if x ≤ 6/100 then 30/1000 else 0) +
  (if x ≤ 12/100 then 39/1000 else 0) +
  (if x ≤ 18/100 then 54/1000 else 0) +
  (if x ≤ 24/100 then 80/1000 else 0) +
  (if x ≤ 30/100 then 127/1000 else 0) +
  (if x ≤ 32/100 then 50/1000 else 0)

def slabG (x : ℝ) : ℝ := 821/2000+(1/2-x)*slabTail x
def slabC (t : ℝ) : ℝ := (3/5)/Real.sqrt (1+(25*t/17)^2)

theorem slabG_linear_envelope (x : ℝ) (hx0 : 0 ≤ x) :
    (3/5)*(1-x) ≤ slabG x := by
  by_cases h0 : x ≤ 6/100
  · simp only [slabG,slabTail,if_pos h0,if_pos (show x ≤ 12/100 by linarith only [h0]),if_pos (show x ≤ 18/100 by linarith only [h0]),if_pos (show x ≤ 24/100 by linarith only [h0]),if_pos (show x ≤ 30/100 by linarith only [h0]),if_pos (show x ≤ 32/100 by linarith only [h0])]
    linarith only [hx0]
  · push_neg at h0
    by_cases h1 : x ≤ 12/100
    · simp only [slabG,slabTail,if_neg (not_le.mpr h0),if_pos h1,if_pos (show x ≤ 18/100 by linarith only [h1]),if_pos (show x ≤ 24/100 by linarith only [h1]),if_pos (show x ≤ 30/100 by linarith only [h1]),if_pos (show x ≤ 32/100 by linarith only [h1])]
      linarith only [h0]
    · push_neg at h1
      by_cases h2 : x ≤ 18/100
      · simp only [slabG,slabTail,if_neg (not_le.mpr h0),if_neg (not_le.mpr h1),if_pos h2,if_pos (show x ≤ 24/100 by linarith only [h2]),if_pos (show x ≤ 30/100 by linarith only [h2]),if_pos (show x ≤ 32/100 by linarith only [h2])]
        linarith only [h1]
      · push_neg at h2
        by_cases h3 : x ≤ 24/100
        · simp only [slabG,slabTail,if_neg (not_le.mpr h0),if_neg (not_le.mpr h1),if_neg (not_le.mpr h2),if_pos h3,if_pos (show x ≤ 30/100 by linarith only [h3]),if_pos (show x ≤ 32/100 by linarith only [h3])]
          linarith only [h2]
        · push_neg at h3
          by_cases h4 : x ≤ 30/100
          · simp only [slabG,slabTail,if_neg (not_le.mpr h0),if_neg (not_le.mpr h1),if_neg (not_le.mpr h2),if_neg (not_le.mpr h3),if_pos h4,if_pos (show x ≤ 32/100 by linarith only [h4])]
            linarith only [h3]
          · push_neg at h4
            by_cases h5 : x ≤ 32/100
            · simp only [slabG,slabTail,if_neg (not_le.mpr h0),if_neg (not_le.mpr h1),if_neg (not_le.mpr h2),if_neg (not_le.mpr h3),if_neg (not_le.mpr h4),if_pos h5]
              linarith only [h4]
            · push_neg at h5
              simp only [slabG,slabTail,if_neg (not_le.mpr h0),if_neg (not_le.mpr h1),if_neg (not_le.mpr h2),if_neg (not_le.mpr h3),if_neg (not_le.mpr h4),if_neg (not_le.mpr h5)]
              linarith only [h5]

theorem slabG_floor (x : ℝ) (hx : x ≤ 1/2) : (821/2000:ℝ) ≤ slabG x := by
  have htail : 0 ≤ slabTail x := by
    unfold slabTail
    positivity
  unfold slabG
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) htail)

theorem slab_box_comparison (t s : ℝ) (ht : 0 ≤ t) (hs : 17/25 ≤ s) :
    slabC t*Real.sqrt (s^2+t^2) ≤ (3/5)*s := by
  have hM : |t| ≤ (25*t/17)*s := by
    rw [abs_of_nonneg ht]
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 25*t/17 by positivity)
    nlinarith only [h]
  have hroot := (euclidean_chord_bound s t (25*t/17) (by linarith) hM).2
  have hden : 0 < Real.sqrt (1+(25*t/17)^2) := by positivity
  have hh := mul_le_mul_of_nonneg_left hroot (show 0 ≤ slabC t by unfold slabC; positivity)
  apply hh.trans_eq
  unfold slabC
  field_simp
  ring

theorem slabG_euclidean_envelope (t x : ℝ) (ht : 0 ≤ t) (h0 : 0 ≤ x) (hx : x ≤ 1/2) :
    slabC t*Real.sqrt ((1-x)^2+t^2) ≤ slabG x := by
  by_cases h : x ≤ 8/25
  · exact (slab_box_comparison t (1-x) ht (by linarith)).trans (slabG_linear_envelope x h0)
  · have hlin : 0 ≤ 1-x := by linarith
    have hs : 1-x ≤ 17/25 := by linarith [lt_of_not_ge h]
    have hh := pow_le_pow_left₀ hlin hs 2
    have hsqrt : Real.sqrt ((1-x)^2+t^2) ≤ Real.sqrt ((17/25:ℝ)^2+t^2) :=
      Real.sqrt_le_sqrt (add_le_add_right hh _)
    have hc : 0 ≤ slabC t := by unfold slabC; positivity
    exact (mul_le_mul_of_nonneg_left hsqrt hc).trans
      ((slab_box_comparison t (17/25) ht le_rfl).trans
        ((by norm_num : (3/5:ℝ)*(17/25) ≤ 821/2000).trans (slabG_floor x hx)))


theorem slabC_exact_boundary :
    slabC (3/10) = (102:ℝ)/(5*Real.sqrt 1381) := by
  have h : Real.sqrt (1+(25*(3/10:ℝ)/17)^2) = Real.sqrt 1381/34 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    simp only [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1381)]
    norm_num
  rw [slabC,h]
  field_simp
  ring

theorem slabC_rational_lower (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 3/10) :
    (17/31:ℝ) < slabC t := by
  have h1 : 0 ≤ 25*t/17 := by positivity
  have h2 : 25*t/17 ≤ 15/34 := by linarith
  have hq := pow_le_pow_left₀ h1 h2 2
  have hd : 0 < Real.sqrt (1+(25*t/17)^2) := by positivity
  have hb : Real.sqrt (1+(25*t/17)^2) < 186/170 := by
    apply (Real.sqrt_lt (by positivity) (by norm_num)).2
    norm_num at hq ⊢
    linarith only [hq]
  unfold slabC
  apply (lt_div_iff₀ hd).2
  nlinarith only [hb]

theorem slab_weighted_transfer {ι : Type*} (S : Finset ι) (x : ι → ℝ) (D t O E : ℝ)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (ht₁ : t ≤ 3/10)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1/2)
    (havg : D*((∑ i ∈ S,slabG (x i))-19/50) ≤ E)
    (hroot : O ≤ D*((∑ i ∈ S,Real.sqrt ((1-x i)^2+t^2))-Real.sqrt (1+t^2))) :
    slabC t*O ≤ E := by
  have hc : 0 ≤ slabC t := by unfold slabC; positivity
  have h₁ : 1 ≤ Real.sqrt (1+t^2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg t])
  have h₂ : (19/50:ℝ) ≤ slabC t := by linarith [slabC_rational_lower t ht ht₁]
  have hc₁ : (19/50:ℝ) ≤ slabC t*Real.sqrt (1+t^2) := by
    exact h₂.trans (by simpa using mul_le_mul_of_nonneg_left h₁ hc)
  have hs : slabC t*(∑ i ∈ S,Real.sqrt ((1-x i)^2+t^2)) ≤ ∑ i ∈ S,slabG (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => slabG_euclidean_envelope t (x i) ht (hx i hi).1 (hx i hi).2)
  calc
    _ ≤ slabC t*(D*((∑ i ∈ S,Real.sqrt ((1-x i)^2+t^2))-Real.sqrt (1+t^2))) :=
      mul_le_mul_of_nonneg_left hroot hc
    _ = D*(slabC t*(∑ i ∈ S,Real.sqrt ((1-x i)^2+t^2))-slabC t*Real.sqrt (1+t^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sub_le_sub hs hc₁) hD).trans havg

#print axioms slabC_exact_boundary
#print axioms slabC_rational_lower
#print axioms slab_weighted_transfer

#print axioms slabG_linear_envelope
#print axioms slabG_floor
#print axioms slab_box_comparison
#print axioms slabG_euclidean_envelope

#print axioms weights_total
#print axioms cover_mix_left
#print axioms cover_mix_right
#print axioms cover_mix_center
#print axioms cover_mix_improved
#print axioms mix_le_best
#print axioms finite_improved_weighted_bound
#print axioms euclidean_chord_bound
#print axioms slope_two_thirds_constant

end
end ConvexArcBistarScalar
