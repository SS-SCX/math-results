import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Finset
namespace CCCGTreeCounting

def Address : ℕ → Type
  | 0 => PUnit
  | d+1 => Fin 45 × Address d

instance addressFintype (d : ℕ) : Fintype (Address d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ d ih =>
      letI : Fintype (Address d) := ih
      exact inferInstanceAs (Fintype (Fin 45 × Address d))

theorem address_card (d : ℕ) : Fintype.card (Address d)=45^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      change Fintype.card (Fin 45 × Address d)=45^(d+1)
      rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,Nat.mul_comm]

inductive MarkTree : ℕ → Type
  | leaf (hit : Bool) : MarkTree 0
  | branch {d : ℕ} (hit : Bool) (child : Fin 45 → MarkTree d) : MarkTree (d+1)

def rootHit : {d : ℕ} → MarkTree d → Bool
  | _, .leaf p => p
  | _, .branch p _ => p

def activeChildren {d : ℕ} (child : Fin 45 → MarkTree d) : Finset (Fin 45) :=
  Finset.univ.filter (fun i => rootHit (child i) = true)

def Valid : {d : ℕ} → MarkTree d → Prop
  | _, .leaf _ => True
  | _, .branch p child => (p=true → (activeChildren child).card≤44) ∧ ∀ i, Valid (child i)

def prepend {d : ℕ} (i : Fin 45) : Address d ↪ Address (d+1) :=
  ⟨fun x => (i,x), fun _ _ h => congrArg Prod.snd h⟩

noncomputable def hitLeaves : {d : ℕ} → MarkTree d → Finset (Address d)
  | _, .leaf p => if p then {PUnit.unit} else ∅
  | _, .branch p child => by
      classical
      exact if p then (activeChildren child).biUnion
        (fun i => (hitLeaves (child i)).map (prepend i)) else ∅

theorem mem_hitLeaves_branch {d : ℕ} (p : Bool) (child : Fin 45 → MarkTree d)
    (i : Fin 45) (x : Address d) :
    (show Address (d+1) from (i,x)) ∈ hitLeaves (.branch p child) ↔
      p=true ∧ rootHit (child i)=true ∧ x∈hitLeaves (child i) := by
  classical
  cases p
  · simp [hitLeaves]
  · simp only [hitLeaves, Bool.true_eq, ↓reduceIte,true_and,Finset.mem_biUnion]
    constructor
    · rintro ⟨j,hj,hmem⟩
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hmem
      change (j,y)=(i,x) at he
      have hji : j=i := congrArg Prod.fst he
      have hyx : y=x := congrArg Prod.snd he
      subst j
      subst y
      exact ⟨by simpa [activeChildren] using hj,hy⟩
    · rintro ⟨hi,hx⟩
      refine ⟨i,by simpa [activeChildren] using hi,Finset.mem_map.mpr ⟨x,hx,?_⟩⟩
      rfl

theorem valid_hitLeaves_card {d : ℕ} (T : MarkTree d) (hT : Valid T) :
    (hitLeaves T).card≤44^d := by
  classical
  induction T with
  | leaf p => cases p <;> simp [hitLeaves]
  | @branch d p child ih =>
      cases p
      · simp [hitLeaves]
      · have hroot : (activeChildren child).card≤44 := hT.1 rfl
        have hchild : ∀ i, ((hitLeaves (child i)).map (prepend i)).card≤44^d :=
          fun i => by rw [Finset.card_map]; exact ih i (hT.2 i)
        simp only [hitLeaves, Bool.true_eq, ↓reduceIte]
        calc
          _ ≤ (activeChildren child).card * 44^d :=
            Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => hchild i)
          _ ≤ 44^(d+1) := by simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_right (44^d) hroot

noncomputable def covered {ι : Type*} {d : ℕ} (S : Finset ι) (T : ι → MarkTree d) :
    Finset (Address d) := by
  classical
  exact S.biUnion (fun i => hitLeaves (T i))

theorem covered_card {ι : Type*} {d : ℕ} (S : Finset ι) (T : ι → MarkTree d)
    (H : ∀ i∈S, Valid (T i)) : (covered S T).card≤S.card*44^d := by
  classical
  unfold covered
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun i hi => valid_hitLeaves_card (T i) (H i hi))

theorem exists_unhit {ι : Type*} {d : ℕ} (S : Finset ι) (T : ι → MarkTree d)
    (H : ∀ i∈S, Valid (T i)) (hsize : S.card*44^d<45^d) :
    ∃ x : Address d, ∀ i∈S, x∉hitLeaves (T i) := by
  classical
  by_contra! hnone
  have hu : (Finset.univ : Finset (Address d)) ⊆ covered S T := by
    intro x _
    obtain ⟨i,hi,hxi⟩ := hnone x
    change x∈S.biUnion (fun i => hitLeaves (T i))
    exact Finset.mem_biUnion.2 ⟨i,hi,hxi⟩
  have hh := (Finset.card_le_card hu).trans (covered_card S T H)
  rw [Finset.card_univ,address_card] at hh
  exact (not_le_of_gt hsize) hh

theorem growth_comparison (d : ℕ) : (d+45)*44^d≤45^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
      have h : (d+1+45)*44≤45*(d+45) := by omega
      calc
        (d+1+45)*44^(d+1) = ((d+1+45)*44)*44^d := by rw [pow_succ]; ac_rfl
        _ ≤ (45*(d+45))*44^d := Nat.mul_le_mul_right _ h
        _ = 45*((d+45)*44^d) := by rw [Nat.mul_assoc]
        _ ≤ 45*45^(d+1) := Nat.mul_le_mul_left 45 ih
        _ = 45^(d+1+1) := by rw [pow_succ 45 (d+1)]; exact Nat.mul_comm _ _

theorem explicit_depth (L : ℕ) : L*44^(44*L+1)<45^(44*L+1) := by
  rw [pow_succ 44]
  calc
    L*(44^(44*L)*44) = (44*L)*44^(44*L) := by ac_rfl
    _ < (44*L+45)*44^(44*L) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ 45^(44*L+1) := growth_comparison (44*L)

theorem exists_unhit_explicit {ι : Type*} (S : Finset ι)
    (T : ι → MarkTree (44*S.card+1)) (H : ∀ i∈S, Valid (T i)) :
    ∃ x : Address (44*S.card+1), ∀ i∈S, x∉hitLeaves (T i) :=
  exists_unhit S T H (explicit_depth S.card)

def vertexCount (k : ℕ) : ℕ → ℕ
  | 0 => 12*k+16
  | d+1 => 2+45*(vertexCount k d-2)

theorem vertexCount_formula (k d : ℕ) :
    vertexCount k d = 2+(12*k+14)*45^d := by
  induction d with
  | zero => simp [vertexCount]; omega
  | succ d ih =>
      rw [vertexCount,ih,Nat.add_sub_cancel_left,pow_succ]
      congr 1
      ac_rfl

#print axioms mem_hitLeaves_branch
#print axioms address_card
#print axioms valid_hitLeaves_card
#print axioms covered_card
#print axioms exists_unhit
#print axioms growth_comparison
#print axioms explicit_depth
#print axioms exists_unhit_explicit
#print axioms vertexCount_formula
end CCCGTreeCounting
