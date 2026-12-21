import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Pointwise

namespace CuboctaVertexIndex

noncomputable section

abbrev V := Fin 3 → ℝ

@[simp] private theorem fin3two_val : ((2 : Fin 3) : ℕ) = 2 := rfl
@[simp] private theorem fin4two_val : ((2 : Fin 4) : ℕ) = 2 := rfl
@[simp] private theorem fin4three_val : ((3 : Fin 4) : ℕ) = 3 := rfl

def tetra (a : Fin 4) (i : Fin 3) : ℝ :=
  if a.val = 0 ∨ a.val = i.val + 1 then 1/2 else -(1/2)

def Tvertices : Set V := Set.range tetra
def tetrahedron : Set V := convexHull ℝ Tvertices
def C : Set V := tetrahedron - tetrahedron

def Q (x : V) : V := fun j => (2/3 : ℝ) * (∑ i : Fin 3, x i) - x j

def basisVector (i : Fin 3) : V := fun j => if i.val = j.val then 1 else 0

def atom (i : Fin 3) (σ : Bool) : V :=
  (if σ then (2 : ℝ) else -2) • Q (basisVector i)

def Oatoms : Set V := Set.range (fun p : Fin 3 × Bool => atom p.1 p.2)
def O : Set V := convexHull ℝ Oatoms

theorem C_as_hull : C = convexHull ℝ (Tvertices - Tvertices) :=
  (convexHull_sub (R := ℝ) Tvertices Tvertices).symm

theorem difference_mem_C (a b : Fin 4) : tetra a - tetra b ∈ C := by
  rw [C_as_hull]
  apply subset_convexHull ℝ
  exact ⟨tetra a, ⟨a, rfl⟩, tetra b, ⟨b, rfl⟩, rfl⟩

theorem Q_involutive (x : V) : Q (Q x) = x := by
  funext j
  fin_cases j <;> norm_num [Q, Fin.sum_univ_three] <;> ring

theorem Q_expression (x : V) : Q x = ∑ i : Fin 3, x i • Q (basisVector i) := by
  funext j
  fin_cases j <;> simp only [Q, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply] <;>
    norm_num [basisVector]
  · ring
  · ring
  · rw [show x ⟨2, by decide⟩ = x 2 from rfl]
    ring

theorem distinct_difference_shape (a b : Fin 4) (hne : a ≠ b) :
    let d := tetra a - tetra b
    (d 0 = 0 ∧ |d 1| = 1 ∧ |d 2| = 1) ∨
    (d 1 = 0 ∧ |d 0| = 1 ∧ |d 2| = 1) ∨
    (d 2 = 0 ∧ |d 0| = 1 ∧ |d 1| = 1) := by
  fin_cases a <;> fin_cases b <;> norm_num [tetra, Pi.sub_apply] at hne ⊢

theorem Q_difference_l1 (a b : Fin 4) (hne : a ≠ b) :
    (∑ i : Fin 3, |Q (tetra a - tetra b) i|) = 2 := by
  fin_cases a <;> fin_cases b <;>
    simp only [Q, Fin.sum_univ_three, Pi.sub_apply] <;>
    norm_num [tetra, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4/3)] at hne ⊢

theorem atom_mem_O (i : Fin 3) (σ : Bool) : atom i σ ∈ O :=
  subset_convexHull ℝ _ ⟨(i,σ), rfl⟩

theorem zero_mem_O : (0 : V) ∈ O := by
  have h := (convex_convexHull ℝ Oatoms) (atom_mem_O 0 true) (atom_mem_O 0 false)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  convert h using 1
  funext j
  norm_num [atom, Pi.add_apply, Pi.smul_apply]

def chosen (x : V) (i : Fin 3) : V :=
  if 0 ≤ x i then atom i true else atom i false

theorem chosen_mem (x : V) (i : Fin 3) : chosen x i ∈ O := by
  unfold chosen
  split <;> apply atom_mem_O

theorem weight_chosen (x : V) (i : Fin 3) :
    (|x i| / 2 : ℝ) • chosen x i = x i • Q (basisVector i) := by
  funext j
  by_cases h : 0 ≤ x i
  · simp [chosen, h, atom, abs_of_nonneg h, Pi.smul_apply]; ring
  · simp [chosen, h, atom, abs_of_neg (lt_of_not_ge h), Pi.smul_apply]; ring

theorem q_l1_two_imp_mem_O (d : V) (h : (∑ i : Fin 3, |Q d i|) = 2) : d ∈ O := by
  let w : Fin 3 → ℝ := fun i => |Q d i| / 2
  have hw : ∑ i : Fin 3, w i = 1 := by
    simp only [w, Fin.sum_univ_three] at h ⊢
    linarith
  have hsum := (convex_convexHull ℝ Oatoms).sum_mem (t := Finset.univ)
    (w := w) (z := chosen (Q d))
    (fun i _ => by dsimp [w]; positivity) hw (fun i _ => chosen_mem (Q d) i)
  have hrep : (∑ i : Fin 3, w i • chosen (Q d) i) = d := by
    simp only [w, weight_chosen, ← Q_expression, Q_involutive]
  rwa [hrep] at hsum

theorem difference_mem_O (a b : Fin 4) : tetra a - tetra b ∈ O := by
  by_cases h : a = b
  · rw [h, sub_self]
    exact zero_mem_O
  · exact q_l1_two_imp_mem_O _ (Q_difference_l1 a b h)

theorem circumscribes : C ⊆ O := by
  rw [C_as_hull]
  apply convexHull_min _ (convex_convexHull ℝ Oatoms)
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact difference_mem_O a b

def firstIndex (i : Fin 3) : Fin 4 := i.succ
def secondIndex (i : Fin 3) : Fin 4 := if i.val = 0 then 2 else 1
def thirdIndex (i : Fin 3) : Fin 4 := if i.val = 2 then 2 else 3

def signedDifference (σ : Bool) (a b : Fin 4) : V :=
  if σ then tetra a - tetra b else tetra b - tetra a

theorem signed_difference_mem (σ : Bool) (a b : Fin 4) : signedDifference σ a b ∈ C := by
  cases σ <;> exact difference_mem_C _ _

def aPart (i : Fin 3) (σ : Bool) := signedDifference σ 0 (firstIndex i)
def bPart (i : Fin 3) (σ : Bool) := signedDifference σ (secondIndex i) (firstIndex i)
def cPart (i : Fin 3) (σ : Bool) := signedDifference σ (thirdIndex i) (firstIndex i)

def innerPoint (i : Fin 3) (σ : Bool) : V :=
  (3/5 : ℝ) • aPart i σ + (1/5 : ℝ) • bPart i σ + (1/5 : ℝ) • cPart i σ

theorem inner_point_mem_C (i : Fin 3) (σ : Bool) : innerPoint i σ ∈ C := by
  have hC : Convex ℝ C := by
    rw [C_as_hull]
    exact convex_convexHull ℝ _
  let w : Fin 3 → ℝ := fun j => if j.val = 0 then 3/5 else 1/5
  let z : Fin 3 → V := fun j => if j.val = 0 then aPart i σ else if j.val = 1 then bPart i σ else cPart i σ
  have h := hC.sum_mem (t := Finset.univ) (w := w) (z := z)
    (by intro j _; fin_cases j <;> norm_num [w])
    (by rw [Fin.sum_univ_three]; change (3/5 : ℝ) + 1/5 + 1/5 = 1; norm_num)
    (by intro j _; fin_cases j <;> exact signed_difference_mem _ _ _)
  simpa [w, z, innerPoint, Fin.sum_univ_three] using h

theorem inner_point_scaled (i : Fin 3) (σ : Bool) :
    (5/3 : ℝ) • innerPoint i σ = atom i σ := by
  funext j
  fin_cases i <;> cases σ <;> fin_cases j <;>
    simp only [innerPoint, aPart, bPart, cPart, signedDifference, atom, Q, Fin.sum_univ_three,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply] <;>
    norm_num [firstIndex, secondIndex, thirdIndex, tetra, basisVector]

theorem atom_in_scaled_C (i : Fin 3) (σ : Bool) : atom i σ ∈ (5/3 : ℝ) • C :=
  Set.mem_smul_set.mpr ⟨innerPoint i σ, inner_point_mem_C i σ, inner_point_scaled i σ⟩

theorem atom_gauge_le (i : Fin 3) (σ : Bool) : gauge C (atom i σ) ≤ 5/3 :=
  gauge_le_of_mem (by norm_num) (atom_in_scaled_C i σ)

theorem indexed_gauge_sum_le_ten : (∑ p : Fin 3 × Bool, gauge C (atom p.1 p.2)) ≤ 10 := by
  calc
    _ ≤ ∑ _p : Fin 3 × Bool, (5/3 : ℝ) := Finset.sum_le_sum fun p _ => atom_gauge_le p.1 p.2
    _ = _ := by simp [Fintype.card_prod]; norm_num

def vertexIndex (K : Set V) : ℝ :=
  sInf {c : ℝ | ∃ s : Finset V, K ⊆ convexHull ℝ (s : Set V) ∧
    c = ∑ v ∈ s, gauge K v}

def enclosureFinset : Finset V := by
  classical
  exact Finset.univ.image (fun p : Fin 3 × Bool => atom p.1 p.2)

theorem coe_enclosureFinset : (enclosureFinset : Set V) = Oatoms := by
  classical
  ext v
  simp [enclosureFinset, Oatoms]

theorem enclosure_card_le_six : enclosureFinset.card ≤ 6 := by
  classical
  unfold enclosureFinset
  exact Finset.card_image_le.trans (by simp [Fintype.card_prod])

theorem enclosure_gauge_sum_le_ten : (∑ v ∈ enclosureFinset, gauge C v) ≤ 10 := by
  have hcard : (enclosureFinset.card : ℝ) ≤ 6 := by exact_mod_cast enclosure_card_le_six
  calc
    _ ≤ ∑ _v ∈ enclosureFinset, (5/3 : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      change v ∈ (enclosureFinset : Set V) at hv
      rw [coe_enclosureFinset] at hv
      obtain ⟨⟨i,b⟩, rfl⟩ := hv
      exact atom_gauge_le i b
    _ = (enclosureFinset.card : ℝ) * (5/3) := by simp
    _ ≤ 10 := by linarith

theorem vertex_index_le_ten : vertexIndex C ≤ 10 := by
  refine le_trans (csInf_le ?_ ?_) enclosure_gauge_sum_le_ten
  · refine ⟨0, ?_⟩
    rintro c ⟨s, _, rfl⟩
    exact Finset.sum_nonneg fun v _ => gauge_nonneg v
  · refine ⟨enclosureFinset, ?_, rfl⟩
    rw [coe_enclosureFinset]
    exact circumscribes

theorem vertex_index_ne_twelve : vertexIndex C ≠ 12 := by
  have h := vertex_index_le_ten
  intro he
  rw [he] at h
  norm_num at h

#print axioms C_as_hull
#print axioms Q_involutive
#print axioms distinct_difference_shape
#print axioms Q_difference_l1
#print axioms circumscribes
#print axioms inner_point_mem_C
#print axioms inner_point_scaled
#print axioms atom_in_scaled_C
#print axioms indexed_gauge_sum_le_ten
#print axioms enclosure_gauge_sum_le_ten
#print axioms vertex_index_le_ten
#print axioms vertex_index_ne_twelve

end

end CuboctaVertexIndex
