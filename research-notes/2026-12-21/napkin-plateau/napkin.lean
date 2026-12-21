import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter

namespace SparseNapkinRenewal

noncomputable section

structure Block where
  pivotLeft : Bool
  otherLeft : Bool
  geomLength : ℕ

def seats (b : Block) : ℕ := if b.pivotLeft then 3 else 3+b.geomLength

def skipped (b : Block) : ℕ := if b.pivotLeft && b.otherLeft then 1 else 0

def reward (b : Block) : ℕ := if b.pivotLeft && b.otherLeft then 0 else 1

def active (b : Block) : ℕ := seats b - skipped b

theorem block_identities (b : Block) :
    seats b = active b + skipped b ∧ reward b + skipped b = 1 := by
  obtain ⟨a,c,g⟩ := b
  cases a <;> cases c <;> simp [seats, skipped, reward, active]

theorem block_prefix_identities (B : ℕ → Block) (n : ℕ) :
    (∑ i ∈ Finset.range n, active (B i)) + (∑ i ∈ Finset.range n, skipped (B i)) =
      (∑ i ∈ Finset.range n, seats (B i)) ∧
    (∑ i ∈ Finset.range n, reward (B i)) + (∑ i ∈ Finset.range n, skipped (B i)) = n := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (block_identities (B i)).1.symm)
  · rw [← Finset.sum_add_distrib]
    simp [(block_identities _).2]

def geomMass (p : ℝ) (k : ℕ) : ℝ := p * (1-p)^k

theorem geom_probability_mass (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
    HasSum (geomMass p) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h1) (sub_lt_self 1 hp)).mul_left p
  have hval : p * (1-(1-p))⁻¹ = 1 := by
    rw [show 1-(1-p)=p by ring, mul_inv_cancel₀ hp.ne']
  rw [hval] at h
  exact h

theorem geom_mean_length (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
    HasSum (fun k : ℕ => ((k:ℝ)+1) * geomMass p k) (1/p) := by
  have hr0 := sub_nonneg.mpr h1
  have hr1 := sub_lt_self 1 hp
  have hS := hasSum_geometric_of_lt_one hr0 hr1
  have hK := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖1-p‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have h := (hK.add hS).mul_left p
  convert h using 1
  · funext k
    simp only [geomMass, Pi.add_apply]
    ring
  · rw [show 1-(1-p)=p by ring]
    field_simp [hp.ne']; ring

theorem conditional_seat_mean (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (a c : Bool) :
    HasSum (fun k : ℕ => (seats ⟨a,c,k+1⟩ : ℝ) * geomMass p k)
      (if a then 3 else 3+1/p) := by
  have hG := geom_probability_mass p hp h1
  have hR := geom_mean_length p hp h1
  cases a
  · have h := (hG.mul_left (3:ℝ)).add hR
    convert h using 1
    · funext k
      simp [seats]
      ring
    · simp
  · simpa [seats] using hG.mul_left (3:ℝ)

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def coinPairMean (p : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool × Bool, coin p a.1 * coin p a.2 * f a.1 a.2

def meanSeats (p : ℝ) : ℝ := 2+1/p
def meanSkipped (p : ℝ) : ℝ := p^2
def meanReward (p : ℝ) : ℝ := 1-p^2
def meanActive (p : ℝ) : ℝ := meanSeats p - meanSkipped p

theorem exact_weighted_seat_mean (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
    coinPairMean p (fun a c => ∑' k : ℕ, (seats ⟨a,c,k+1⟩ : ℝ) * geomMass p k) = meanSeats p := by
  have hh : (fun a c => ∑' k : ℕ, (seats ⟨a,c,k+1⟩ : ℝ) * geomMass p k) =
      fun a (_c : Bool) => if a then 3 else 3+1/p := by
    funext a c
    exact (conditional_seat_mean p hp h1 a c).tsum_eq
  rw [hh]
  simp [coinPairMean, coin, Fintype.sum_prod_type, Fintype.sum_bool, meanSeats]
  field_simp [hp.ne']; ring

theorem exact_weighted_skip_mean (p : ℝ) :
    coinPairMean p (fun a c => (skipped ⟨a,c,0⟩ : ℝ)) = meanSkipped p := by
  simp [coinPairMean, coin, Fintype.sum_prod_type, Fintype.sum_bool, skipped, meanSkipped]
  ring

theorem exact_weighted_reward_mean (p : ℝ) :
    coinPairMean p (fun a c => (reward ⟨a,c,0⟩ : ℝ)) = meanReward p := by
  simp [coinPairMean, coin, Fintype.sum_prod_type, Fintype.sum_bool, reward, meanReward]
  ring


theorem active_cast_identity (b : Block) :
    (active b : ℝ) = (seats b : ℝ) - (skipped b : ℝ) := by
  have h : (seats b : ℝ) = (active b : ℝ) + (skipped b : ℝ) := by
    exact_mod_cast (block_identities b).1
  linarith

theorem conditional_active_mean (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (a c : Bool) :
    HasSum (fun k : ℕ => (active ⟨a,c,k+1⟩ : ℝ) * geomMass p k)
      ((if a then 3 else 3+1/p) - (skipped ⟨a,c,0⟩ : ℝ)) := by
  have h := (conditional_seat_mean p hp h1 a c).sub
    ((geom_probability_mass p hp h1).mul_left (skipped ⟨a,c,0⟩ : ℝ))
  convert h using 1
  · funext k
    rw [active_cast_identity]
    have he : skipped ⟨a,c,k+1⟩ = skipped ⟨a,c,0⟩ := rfl
    simp only [he, Pi.sub_apply]
    ring
  · simp

theorem exact_weighted_active_mean (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) :
    coinPairMean p (fun a c => ∑' k : ℕ, (active ⟨a,c,k+1⟩ : ℝ) * geomMass p k) = meanActive p := by
  have hh : (fun a c => ∑' k : ℕ, (active ⟨a,c,k+1⟩ : ℝ) * geomMass p k) =
      fun a c => (if a then 3 else 3+1/p) - (skipped ⟨a,c,0⟩ : ℝ) := by
    funext a c
    exact (conditional_active_mean p hp h1 a c).tsum_eq
  rw [hh]
  simp [coinPairMean, coin, Fintype.sum_prod_type, Fintype.sum_bool,
    skipped, meanActive, meanSeats, meanSkipped]
  field_simp [hp.ne']; ring

def threshold (p : ℝ) : ℝ := meanActive p / meanSeats p
def rewardRate (p : ℝ) : ℝ := meanReward p / meanSeats p

theorem threshold_formula (p : ℝ) (hp : 0 < p) :
    threshold p = 1-p^3/(1+2*p) := by
  have hp' : (1 : ℝ)+2*p ≠ 0 := by positivity
  have hS : meanSeats p = (1+2*p)/p := by
    unfold meanSeats
    field_simp [hp.ne']; ring
  unfold threshold meanActive meanSkipped
  rw [hS]
  field_simp [hp.ne', hp']; ring

theorem reward_formula (p : ℝ) (hp : 0 < p) :
    rewardRate p = p*(1-p)*(1+p)/(1+2*p) := by
  have hd : (1 : ℝ)+2*p ≠ 0 := by positivity
  have hS : meanSeats p = (1+2*p)/p := by
    unfold meanSeats
    field_simp [hp.ne']; ring
  unfold rewardRate meanReward
  rw [hS]
  field_simp [hp.ne', hd]; ring

theorem fair_exact :
    meanSeats (1/2) = 4 ∧ meanSkipped (1/2) = 1/4 ∧ meanReward (1/2) = 3/4 ∧
      meanActive (1/2) = 15/4 ∧ threshold (1/2) = 15/16 ∧ rewardRate (1/2) = 3/16 := by
  norm_num [meanSeats, meanSkipped, meanReward, meanActive, threshold, rewardRate]

def budget (d : ℝ) (n : ℕ) : ℕ := ⌊d*(n:ℝ)⌋₊

theorem budget_ratio_tendsto (d : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun n : ℕ => (budget d n : ℝ)/(n:ℝ)) atTop (𝓝 d) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (K+1)] with n hn
  have hn' : 0 < (n:ℝ) := by
    have hn0 : 0 < n := by omega
    exact_mod_cast hn0
  have hlow : (budget d n : ℝ) ≤ d * (n:ℝ) :=
    Nat.floor_le (mul_nonneg hd hn'.le)
  have hup : d * (n:ℝ) < (budget d n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hratio : (budget d n : ℝ)/(n:ℝ) ≤ d := (div_le_iff₀ hn').mpr hlow
  have hgap : d - (budget d n : ℝ)/(n:ℝ) < 1/(n:ℝ) := by
    rw [sub_div' hn'.ne', div_lt_div_iff_of_pos_right hn']
    linarith
  have hkn : (K:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hInv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (show (0:ℝ)<(K:ℝ)+1 by positivity) hkn
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hratio), neg_sub]
  exact (hgap.trans_le hInv).trans hK

theorem cast_nat_sub_max (x y : ℕ) :
    ((x-y:ℕ):ℝ) = max 0 ((x:ℝ) - (y:ℝ)) := by
  by_cases h : y ≤ x
  · have h' : (y:ℝ) ≤ (x:ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr h')]
  · have hs : x ≤ y := by omega
    have hs' : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast hs
    rw [Nat.sub_eq_zero_of_le hs, Nat.cast_zero, max_eq_left (sub_nonpos.mpr hs')]

theorem budget_excess_tendsto_zero (A : ℕ → ℕ) (d a : ℝ) (hd : 0 ≤ d) (had : a ≤ d)
    (hA : Tendsto (fun n : ℕ => (A n:ℝ)/(n:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => ((A n - budget d n : ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).max
    (hA.sub (budget_ratio_tendsto d hd))
  rw [max_eq_left (sub_nonpos.mpr had)] at h
  convert h using 1
  funext n
  rw [cast_nat_sub_max, ← max_div_div_right (Nat.cast_nonneg n), zero_div, sub_div]

theorem budget_reward_squeeze (A : ℕ → ℕ) (full sparse : ℕ → ℝ) (d a r : ℝ)
    (hd : 0 ≤ d) (had : a ≤ d)
    (hA : Tendsto (fun n : ℕ => (A n:ℝ)/(n:ℝ)) atTop (𝓝 a))
    (hfull : Tendsto full atTop (𝓝 r))
    (hbounds : ∀ n, full n - ((A n-budget d n:ℕ):ℝ)/(n:ℝ) ≤ sparse n ∧ sparse n ≤ full n) :
    Tendsto sparse atTop (𝓝 r) := by
  have hlo := hfull.sub (budget_excess_tendsto_zero A d a hd had hA)
  rw [sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hfull
    (fun n => (hbounds n).1) (fun n => (hbounds n).2)

#print axioms block_identities
#print axioms block_prefix_identities
#print axioms geom_probability_mass
#print axioms geom_mean_length
#print axioms conditional_seat_mean
#print axioms exact_weighted_seat_mean
#print axioms exact_weighted_skip_mean
#print axioms exact_weighted_reward_mean
#print axioms exact_weighted_active_mean
#print axioms threshold_formula
#print axioms reward_formula
#print axioms fair_exact
#print axioms budget_ratio_tendsto
#print axioms budget_excess_tendsto_zero
#print axioms budget_reward_squeeze

end

end SparseNapkinRenewal
