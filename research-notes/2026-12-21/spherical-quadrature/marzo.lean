import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

open scoped BigOperators

namespace SignedQuadratureDual
noncomputable section

def negativePart (x : ℝ) : ℝ := max (-x) 0

def negativeMass {ι : Type*} (S : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, negativePart (w i)

def moment {ι : Type*} (S : Finset ι) (w p : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i*p i

def distanceL1 {ι : Type*} (S : Finset ι) (w v : ι → ℝ) : ℝ :=
  ∑ i ∈ S, |w i-v i|

def scaledLInf {ι : Type*} (S : Finset ι) (hne : S.Nonempty) (w v : ι → ℝ) : ℝ :=
  S.sup' hne (fun i => (S.card : ℝ)*|w i-v i|)

theorem node_dual_bound (M w p : ℝ) (hlo : -M ≤ p) (hhi : p ≤ 0) :
    w*p ≤ M*negativePart w := by
  by_cases hw : 0 ≤ w
  · rw [negativePart,max_eq_right (neg_nonpos.mpr hw),mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hw hhi
  · rw [negativePart,max_eq_left (neg_nonneg.mpr (le_of_not_ge hw))]
    have h := mul_le_mul_of_nonpos_left hlo (le_of_not_ge hw)
    linarith only [h]

theorem moment_dual {ι : Type*} (S : Finset ι) (w p : ι → ℝ) (M : ℝ)
    (hp : ∀ i ∈ S, -M ≤ p i ∧ p i ≤ 0) :
    moment S w p ≤ M*negativeMass S w := by
  unfold moment negativeMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => node_dual_bound M (w i) (p i) (hp i hi).1 (hp i hi).2)

theorem exact_positive_moment_lower {ι : Type*} (S : Finset ι) (w p : ι → ℝ) (M I : ℝ)
    (hM : 0 < M) (hp : ∀ i ∈ S, -M ≤ p i ∧ p i ≤ 0) (hI : I = moment S w p) :
    I/M ≤ negativeMass S w := by
  apply (div_le_iff₀ hM).2
  rw [hI, mul_comm]
  exact moment_dual S w p M hp

theorem abs_from_negative_part (x : ℝ) : |x| = x+2*negativePart x := by
  by_cases hz : 0 ≤ x
  · rw [abs_of_nonneg hz,negativePart,max_eq_right (neg_nonpos.mpr hz)]
    ring
  · rw [abs_of_nonpos (le_of_not_ge hz),negativePart,max_eq_left (neg_nonneg.mpr (le_of_not_ge hz))]
    ring

theorem exact_distance_for_equal_mass {ι : Type*} (S : Finset ι) (w v : ι → ℝ)
    (ht : ∑ i ∈ S,w i = ∑ i ∈ S,v i) :
    distanceL1 S w v = 2*negativeMass S (fun i => w i-v i) := by
  simp_rw [distanceL1,negativeMass,abs_from_negative_part]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, sub_self, zero_add]

theorem distance_at_least_negative_mass {ι : Type*} (S : Finset ι) (w v : ι → ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (ht : ∑ i ∈ S,w i = ∑ i ∈ S,v i) :
    2*negativeMass S w ≤ distanceL1 S w v := by
  rw [exact_distance_for_equal_mass S w v ht,negativeMass,negativeMass]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  unfold negativePart
  gcongr
  linarith only [hv i hi]

theorem l1_le_scaled_linf {ι : Type*} (S : Finset ι) (hne : S.Nonempty) (w v : ι → ℝ) :
    distanceL1 S w v ≤ scaledLInf S hne w v := by
  have hN : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  apply le_of_mul_le_mul_left _ hN
  unfold distanceL1 scaledLInf
  rw [Finset.mul_sum]
  have hsum : (∑ i ∈ S, (S.card : ℝ)*|w i-v i|) ≤
      ∑ _i ∈ S, S.sup' hne (fun k => (S.card : ℝ)*|w k-v k|) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.le_sup' (fun k => (S.card : ℝ)*|w k-v k|) hi
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

theorem baseline_moment_sup {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (w v p : ι → ℝ) (M I : ℝ) (hM : 0 < M)
    (hp : ∀ i ∈ S, -M ≤ p i ∧ p i ≤ 0) (hI : I = moment S w p)
    (hv : ∀ i ∈ S, 0 ≤ v i) (ht : ∑ i ∈ S,w i = ∑ i ∈ S,v i) :
    2*(I/M) ≤ scaledLInf S hne w v := by
  have h := mul_le_mul_of_nonneg_left (exact_positive_moment_lower S w p M I hM hp hI)
    (show (0:ℝ) ≤ 2 by norm_num)
  exact h.trans ((distance_at_least_negative_mass S w v hv ht).trans (l1_le_scaled_linf S hne w v))

theorem witness_negative_node {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (w p : ι → ℝ) (M I : ℝ) (hM : 0 < M) (hIp : 0 < I)
    (hp : ∀ i ∈ S, -M ≤ p i ∧ p i ≤ 0) (hI : I = moment S w p) :
    ∃ i ∈ S, (S.card : ℝ)*w i ≤ -(I/M) := by
  have hN : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  let z := I/M/(S.card : ℝ)
  have hz : 0 < z := by dsimp [z]; positivity
  by_contra hn
  push_neg at hn
  have hp_lt (i : ι) (hi : i ∈ S) : negativePart (w i) < z := by
    unfold negativePart
    apply max_lt_iff.mpr ⟨?_,hz⟩
    have h := hn i hi
    apply (lt_div_iff₀ hN).mpr
    linarith only [h]
  have hh := Finset.sum_lt_sum_of_nonempty hne hp_lt
  change negativeMass S w < ∑ _i ∈ S,z at hh
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have he : (S.card : ℝ)*z = I/M := by
    dsimp [z]
    field_simp
    ring
  rw [he] at hh
  exact (not_lt_of_ge (exact_positive_moment_lower S w p M I hM hp hI)) hh

theorem uniform_baseline_sharp_side {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (w p : ι → ℝ) (M I : ℝ) (hM : 0 < M) (hIp : 0 < I)
    (hp : ∀ i ∈ S, -M ≤ p i ∧ p i ≤ 0) (hI : I = moment S w p) :
    1+I/M ≤ scaledLInf S hne w (fun _ => 1/(S.card : ℝ)) := by
  obtain ⟨i, hi, hw⟩ := witness_negative_node S hne w p M I hM hIp hp hI
  have hN : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hdiv : 0 < I/M := by positivity
  have hw' : (S.card : ℝ)*w i-1 ≤ 0 := by linarith only [hw,hdiv]
  have he : (S.card : ℝ)*|w i-(1/(S.card : ℝ))| =
      |(S.card : ℝ)*w i-1| := by
    rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN, mul_sub, mul_one_div_cancel (ne_of_gt hN)]
  unfold scaledLInf
  calc
    1+I/M ≤ (S.card : ℝ)*|w i-1/(S.card : ℝ)| := by
      rw [he,abs_of_nonpos hw']
      linarith only [hw]
    _ ≤ _ := Finset.le_sup' (fun k => (S.card : ℝ)*|w k-1/(S.card : ℝ)|) hi

theorem multiple_witness_envelope {ι κ : Type*} (S : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (p : κ → ι → ℝ) (M : ℝ)
    (hp : ∀ i ∈ S, -M ≤ ∑ j ∈ J, p j i ∧ (∑ j ∈ J,p j i) ≤ 0) :
    (∑ j ∈ J,moment S w (p j)) ≤ M*negativeMass S w := by
  have h := moment_dual S w (fun i => ∑ j ∈ J,p j i) M hp
  unfold moment at h ⊢
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  exact h

#print axioms node_dual_bound
#print axioms moment_dual
#print axioms exact_positive_moment_lower
#print axioms abs_from_negative_part
#print axioms exact_distance_for_equal_mass
#print axioms distance_at_least_negative_mass
#print axioms l1_le_scaled_linf
#print axioms baseline_moment_sup
#print axioms witness_negative_node
#print axioms uniform_baseline_sharp_side
#print axioms multiple_witness_envelope

end
end SignedQuadratureDual
