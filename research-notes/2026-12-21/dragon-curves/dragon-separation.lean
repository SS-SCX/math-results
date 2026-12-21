import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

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

#print axioms DragonGeometryBridge.cross_same_segment
#print axioms DragonGeometryBridge.cross_segment_linear
#print axioms DragonGeometryBridge.strict_interp
#print axioms DragonGeometryBridge.segment_separated
#print axioms DragonGeometryBridge.disk_separated
#print axioms DragonGeometryBridge.disk_separated_integral_sign

#print axioms DragonGeometryBridge.certificate_all_stages
