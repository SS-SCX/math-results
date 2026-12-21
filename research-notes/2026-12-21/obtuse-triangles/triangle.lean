import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace DrivasRetakhSlices

variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Triple (α : Type*) := α × α × α

def pairA : α × α ↪ Triple α :=
  ⟨fun p => (p.1,p.1,p.2), by intro a b h; exact Prod.ext (congrArg (fun q : Triple α => q.1) h) (congrArg (fun q => q.2.2) h)⟩
def pairB : α × α ↪ Triple α :=
  ⟨fun p => (p.1,p.2,p.1), by intro a b h; exact Prod.ext (congrArg (fun q : Triple α => q.1) h) (congrArg (fun q => q.2.1) h)⟩
def pairC : α × α ↪ Triple α :=
  ⟨fun p => (p.2,p.1,p.1), by intro a b h; exact Prod.ext (congrArg (fun q => q.2.1) h) (congrArg Prod.fst h)⟩
def tripleDiag : α ↪ Triple α :=
  ⟨fun p => (p,p,p), by intro a b h; exact congrArg Prod.fst h⟩

def aSet : Finset (Triple α) := (Finset.univ : Finset α).offDiag.map pairA
def bSet : Finset (Triple α) := (Finset.univ : Finset α).offDiag.map pairB
def cSet : Finset (Triple α) := (Finset.univ : Finset α).offDiag.map pairC
def identical : Finset (Triple α) := (Finset.univ : Finset α).map tripleDiag
def exactlyTwo : Finset (Triple α) := aSet ∪ bSet ∪ cSet

theorem mem_aSet (a b c : α) :
    (a,b,c) ∈ (aSet : Finset (Triple α)) ↔ a = b ∧ a ≠ c := by
  rw [aSet, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩, h, hxy⟩
    have hn : x ≠ y := (Finset.mem_offDiag.mp h).2.2
    change (x,x,y) = (a,b,c) at hxy
    cases hxy
    exact ⟨rfl, hn⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(a,c), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩,rfl⟩

theorem mem_bSet (a b c : α) :
    (a,b,c) ∈ (bSet : Finset (Triple α)) ↔ a = c ∧ a ≠ b := by
  rw [bSet, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩, h, hxy⟩
    have hn : x ≠ y := (Finset.mem_offDiag.mp h).2.2
    change (x,y,x) = (a,b,c) at hxy
    cases hxy
    exact ⟨rfl, hn⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(a,b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩,rfl⟩

theorem mem_cSet (a b c : α) :
    (a,b,c) ∈ (cSet : Finset (Triple α)) ↔ b = c ∧ b ≠ a := by
  rw [cSet, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩, h, hxy⟩
    have hn : x ≠ y := (Finset.mem_offDiag.mp h).2.2
    change (y,x,x) = (a,b,c) at hxy
    cases hxy
    exact ⟨rfl, hn⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(b,a), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩,rfl⟩

omit [DecidableEq α] in
theorem mem_identical (a b c : α) :
    (a,b,c) ∈ (identical : Finset (Triple α)) ↔ a = b ∧ b = c := by
  rw [identical, Finset.mem_map]
  constructor
  · rintro ⟨x, _, hx⟩
    change (x,x,x) = (a,b,c) at hx
    cases hx
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨a, Finset.mem_univ _, rfl⟩

theorem mem_exactlyTwo (a b c : α) :
    (a,b,c) ∈ (exactlyTwo : Finset (Triple α)) ↔
      (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ b ≠ a) := by
  simp only [exactlyTwo, Finset.mem_union, mem_aSet, mem_bSet, mem_cSet, or_assoc]

omit [DecidableEq α] in
theorem card_identical : (identical : Finset (Triple α)).card = Fintype.card α := by
  simp [identical]

theorem card_exactlyTwo :
    (exactlyTwo : Finset (Triple α)).card = 3 * (Fintype.card α * (Fintype.card α - 1)) := by
  have hab : Disjoint (aSet : Finset (Triple α)) bSet := Finset.disjoint_left.mpr (by
    rintro ⟨a,b,c⟩ ha hb
    exact ((mem_aSet a b c).mp ha).2 ((mem_bSet a b c).mp hb).1)
  have habc : Disjoint ((aSet : Finset (Triple α)) ∪ bSet) cSet := Finset.disjoint_left.mpr (by
    rintro ⟨a,b,c⟩ hab hc
    have hn := ((mem_cSet a b c).mp hc).2
    rcases Finset.mem_union.mp hab with ha|hb
    · exact hn ((mem_aSet a b c).mp ha).1.symm
    · exact hn (((mem_cSet a b c).mp hc).1.trans ((mem_bSet a b c).mp hb).1.symm))
  rw [exactlyTwo, Finset.card_union_of_disjoint habc, Finset.card_union_of_disjoint hab]
  simp only [aSet, bSet, cSet, Finset.card_map, Finset.offDiag_card, Finset.card_univ]
  simp only [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

noncomputable def uniformMass (S : Finset (Triple α)) : ℝ := (S.card : ℝ) / (Fintype.card (Triple α) : ℝ)

theorem uniform_identical (m : ℕ) (hm : 0 < m) :
    uniformMass (identical : Finset (Triple (Fin m))) = 1 / (m : ℝ)^2 := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [uniformMass, card_identical, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp [hmr]
  ring

theorem uniform_exactlyTwo (m : ℕ) (hm : 0 < m) :
    uniformMass (exactlyTwo : Finset (Triple (Fin m))) =
      3 * ((m : ℝ)-1) / (m : ℝ)^2 := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [uniformMass, card_exactlyTwo, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  field_simp [hmr]
  ring

noncomputable def saddle (s : ℝ) : ℝ := (1-s^2)*(1-s)/2

theorem saddle_factor (s : ℝ) : 16/27 - saddle s = (3*s+1)^2*(5-3*s)/54 := by
  unfold saddle
  ring

theorem saddle_max (s : ℝ) (hs : s ≤ 1) : saddle s ≤ 16/27 := by
  have hp : 0 ≤ (3*s+1)^2*(5-3*s)/54 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  linarith [saddle_factor s]

theorem saddle_eq (s : ℝ) (hs : s ≤ 1) : saddle s = 16/27 ↔ s = -1/3 := by
  constructor
  · intro he
    have he0 := saddle_factor s
    rw [he, sub_self] at he0
    have hp : 0 < 5-3*s := by linarith
    by_contra hn
    have hsq : 0 < (3*s+1)^2 := by
      apply sq_pos_of_ne_zero
      intro hh
      apply hn
      linarith
    have hk := div_pos (mul_pos hsq hp) (show (0:ℝ)<54 by norm_num)
    linarith
  · rintro rfl
    norm_num [saddle]

#print axioms mem_identical
#print axioms mem_exactlyTwo
#print axioms card_identical
#print axioms card_exactlyTwo
#print axioms uniform_identical
#print axioms uniform_exactlyTwo
#print axioms saddle_factor
#print axioms saddle_max
#print axioms saddle_eq

end DrivasRetakhSlices
