import Mathlib.Data.Int.Basic
import Mathlib.Tactic

namespace BenzelCore

def tri (d : ℤ) : ℤ := (d*(d+1))/2
def u (k : ℤ) : ℤ := tri (k-1)
def v (k : ℤ) : ℤ := u k+k
def firstMark (k d : ℤ) : ℤ := v k-1-3*tri d-2*d
def leftCol (k d : ℤ) : ℤ := -1-2*u k+3*tri d+d
def endCol (k d : ℤ) : ℤ := u k+d+1
def middle (k : ℤ) : ℤ := u k-2*k
def split (k : ℤ) : ℤ := u k-3*k+7

theorem twice_tri (d : ℤ) : 2 * tri d = d*(d+1) := by
  unfold tri
  have he : d % 2 = 0 ∨ d % 2 = 1 := by omega
  have ht : (d*(d+1)) % 2 = 0 := by
    rw [Int.mul_emod]
    rcases he with h|h
    · rw [h]; simp
    · rw [h]
      have h' : (d+1)%2=0 := by omega
      rw [h']; norm_num
  omega

theorem tri_succ (d : ℤ) : tri (d+1) = tri d+d+1 := by
  nlinarith [twice_tri d, twice_tri (d+1)]

theorem firstMark_succ (k d : ℤ) :
    firstMark k d = firstMark k (d+1) + 3*(d+1)+2 := by
  unfold firstMark
  rw [tri_succ]
  ring

theorem firstMark_bottom (k : ℤ) : firstMark k (k-1) = 1-k^2 := by
  unfold firstMark v u
  nlinarith [twice_tri (k-1)]

theorem firstMark_top (k : ℤ) : firstMark k 0 = v k-1 := by norm_num [firstMark,tri]

def IsMark (k D t : ℤ) : Prop :=
  (∃ d : ℤ, 0 ≤ d ∧ d ≤ D ∧ t = firstMark k d) ∨
  (∃ d : ℤ, 1 ≤ d ∧ d ≤ D ∧ t = firstMark k d + 3*d+1)
def InBlock (k D t d : ℤ) : Prop :=
  1 ≤ d ∧ d ≤ D ∧ firstMark k d + 1 ≤ t ∧ t ≤ firstMark k d + 3*d

theorem row_partition_aux (k : ℤ) (D : ℕ) (t : ℤ)
    (hlo : firstMark k (D:ℤ) ≤ t) (hhi : t ≤ firstMark k 0) :
    IsMark k (D:ℤ) t ∨ ∃ d, InBlock k (D:ℤ) t d := by
  induction D with
  | zero =>
    exact Or.inl (Or.inl ⟨0,by omega,by omega,by simpa using le_antisymm hhi hlo⟩)
  | succ n ih =>
    have hrec := firstMark_succ k (n:ℤ)
    push_cast at hlo ⊢
    by_cases ht : firstMark k (n:ℤ) ≤ t
    · rcases ih ht with (⟨d,hd,hD,he⟩|⟨d,hd,hD,he⟩)|⟨d,hd,hD,he,hf⟩
      · exact Or.inl (Or.inl ⟨d,hd,by omega,he⟩)
      · exact Or.inl (Or.inr ⟨d,hd,by omega,he⟩)
      · exact Or.inr ⟨d,hd,by omega,he,hf⟩
    · by_cases hb : t = firstMark k ((n:ℤ)+1)
      · exact Or.inl (Or.inl ⟨(n:ℤ)+1,by omega,by omega,hb⟩)
      by_cases hc : t = firstMark k ((n:ℤ)+1)+3*((n:ℤ)+1)+1
      · exact Or.inl (Or.inr ⟨(n:ℤ)+1,by omega,by omega,hc⟩)
      exact Or.inr ⟨(n:ℤ)+1,by omega,by omega,by omega,by omega⟩

theorem row_partition (k t : ℤ) (hk : 2 ≤ k)
    (hlo : 1-k^2 ≤ t) (hhi : t ≤ v k-1) :
    IsMark k (k-1) t ∨ ∃ d, InBlock k (k-1) t d := by
  have hc : ((k-1).toNat : ℤ) = k-1 := Int.toNat_of_nonneg (by omega)
  have h := row_partition_aux k (k-1).toNat t
  rw [hc, firstMark_bottom, firstMark_top] at h
  exact h hlo hhi

def InCore (k t x y : ℤ) : Prop :=
  t+x+y=1 ∧ t ≤ middle k ∧ x ≤ middle k ∧ y ≤ middle k

theorem core_rot (k t x y : ℤ) (h : InCore k t x y) : InCore k x y t := by
  rcases h with ⟨htxy, ht, hx,hy⟩
  exact ⟨by omega,hx,hy,ht⟩

theorem core_row_range (k t x y : ℤ) (hk : 2 ≤ k) (h : InCore k t x y) :
    1-k^2+5*k ≤ t ∧ t ≤ v k-1 := by
  rcases h with ⟨hs,ht,hx,hy⟩
  unfold middle at ht hx hy
  have hu : 2*u k = k^2-k := by
    unfold u
    nlinarith [twice_tri (k-1)]
  unfold v
  constructor <;> linarith

theorem core_block_not_narrow (k t x y d : ℤ) (hk : 2 ≤ k)
    (h : InCore k t x y) (hb : InBlock k (k-1) t d) : d ≤ k-2 := by
  rcases hb with ⟨hd,hd',_,he⟩
  have hl := (core_row_range k t x y hk h).1
  by_contra hn
  have hEq : d = k-1 := by omega
  rw [hEq, firstMark_bottom] at he
  linarith

theorem block_col_width (k d : ℤ) (hd : 1 ≤ d) (hd' : d ≤ k-2) :
    3 ≤ endCol k d - leftCol k d := by
  have hh : 2*(u k-tri d) = (k-1-d)*(k+d) := by
    unfold u
    nlinarith [twice_tri (k-1), twice_tri d]
  have hpos : 0 < (k-1-d)*(k+d) := mul_pos (by omega) (by omega)
  unfold endCol leftCol
  linarith

theorem marked_strip_member (k t x y L E Z : ℤ) (hk : 2 ≤ k)
    (h : InCore k t x y) (hZ : Z = 1-t-L)
    (hz : u k-k+1 ≤ Z) (he : u k+1 ≤ E) : L ≤ x ∧ x < E := by
  rcases h with ⟨hs,ht,hx,hy⟩
  unfold middle at hx hy
  omega

def Bad (k t x : ℤ) : Prop :=
  ∃ d, InBlock k (k-1) t d ∧ x < leftCol k d

theorem bad_low_high (k t x y : ℤ) (hk : 2 ≤ k) (h : InCore k t x y)
    (hb : Bad k t x) : t ≤ split k ∧ split k < y := by
  rcases hb with ⟨d,hb,hleft⟩
  have hn := core_block_not_narrow k t x y d hk h hb
  rcases h with ⟨hs,ht,hx,hy⟩
  rcases hb with ⟨hd,hd',hl,hu⟩
  unfold leftCol at hleft
  unfold firstMark v at hl hu
  unfold middle at hy
  have hyb : u k-k+3-2*d < y := by omega
  have hkd : k ≤ 2*d-4 := by omega
  have htri := twice_tri d
  have hsq : 0 ≤ (2*d-5)^2 := sq_nonneg _
  have hp : 8*d-24 ≤ 3*tri d-d := by nlinarith
  unfold split
  omega

theorem at_most_one_bad (k t x y : ℤ) (hk : 2 ≤ k) (h : InCore k t x y) :
    ¬ (Bad k t x ∧ Bad k x y) ∧
    ¬ (Bad k x y ∧ Bad k y t) ∧
    ¬ (Bad k y t ∧ Bad k t x) := by
  have h' := core_rot k t x y h
  have h'' := core_rot k x y t h'
  constructor
  · rintro ⟨ha,hb⟩
    have h1 := (bad_low_high k t x y hk h ha).1
    have h2 := (bad_low_high k x y t hk h' hb).2
    omega
  constructor
  · rintro ⟨ha,hb⟩
    have h1 := (bad_low_high k x y t hk h' ha).1
    have h2 := (bad_low_high k y t x hk h'' hb).2
    omega
  · rintro ⟨ha,hb⟩
    have h1 := (bad_low_high k y t x hk h'' ha).1
    have h2 := (bad_low_high k t x y hk h hb).2
    omega

def Free (k t x : ℤ) : Prop :=
  ∃ d, InBlock k (k-1) t d ∧ leftCol k d ≤ x ∧ x < endCol k d ∧
    3 ≤ endCol k d-leftCol k d

theorem row_cases (k t x y : ℤ) (hk : 2 ≤ k) (h : InCore k t x y) :
    IsMark k (k-1) t ∨ Bad k t x ∨ Free k t x := by
  have ⟨hl,hu⟩ := core_row_range k t x y hk h
  rcases row_partition k t hk (by omega) hu with hm|⟨d,hd⟩
  · exact Or.inl hm
  · by_cases hlx : x < leftCol k d
    · exact Or.inr (Or.inl ⟨d,hd,hlx⟩)
    · have hdx : x < endCol k d := by
        have h' := h.2.2.1
        unfold middle at h'
        unfold endCol
        have hh := hd.1
        omega
      exact Or.inr (Or.inr ⟨d,hd,by omega,hdx,
        block_col_width k d hd.1 (core_block_not_narrow k t x y d hk h hd)⟩)

theorem rotated_core_dichotomy (k t x y : ℤ) (hk : 2 ≤ k) (h : InCore k t x y) :
    (Free k t x ∨ Free k x y ∨ Free k y t) ∨
    ((IsMark k (k-1) t ∧ IsMark k (k-1) x) ∨
     (IsMark k (k-1) x ∧ IsMark k (k-1) y) ∨
     (IsMark k (k-1) y ∧ IsMark k (k-1) t)) := by
  have h' := core_rot k t x y h
  have h'' := core_rot k x y t h'
  have ht := row_cases k t x y hk h
  have hx := row_cases k x y t hk h'
  have hy := row_cases k y t x hk h''
  have hb := at_most_one_bad k t x y hk h
  tauto

theorem two_directions_of_rotated_cover (k t x y : ℤ) (hk : 2 ≤ k)
    (h : InCore k t x y) (P : Fin 3 → Prop)
    (m0 : IsMark k (k-1) t → P 0)
    (m1 : IsMark k (k-1) x → P 1)
    (m2 : IsMark k (k-1) y → P 2)
    (f0 : Free k t x → P 0 ∧ P 1)
    (f1 : Free k x y → P 1 ∧ P 2)
    (f2 : Free k y t → P 2 ∧ P 0) :
    ∃ a b : Fin 3, a ≠ b ∧ P a ∧ P b := by
  rcases rotated_core_dichotomy k t x y hk h with (h0|h1|h2)|(h0|h1|h2)
  · exact ⟨0,1,by decide,(f0 h0).1,(f0 h0).2⟩
  · exact ⟨1,2,by decide,(f1 h1).1,(f1 h1).2⟩
  · exact ⟨2,0,by decide,(f2 h2).1,(f2 h2).2⟩
  · exact ⟨0,1,by decide,m0 h0.1,m1 h0.2⟩
  · exact ⟨1,2,by decide,m1 h1.1,m2 h1.2⟩
  · exact ⟨2,0,by decide,m2 h2.1,m0 h2.2⟩

theorem fitting_flip_square (bottom left right rows t x : ℤ)
    (ht : bottom ≤ t ∧ t < bottom+3*rows)
    (hx : left ≤ x ∧ x < right) (hw : 3 ≤ right-left) :
    ∃ a b : ℤ, bottom ≤ a ∧ a+3 ≤ bottom+3*rows ∧ (3 : ℤ) ∣ (a-bottom) ∧
      a ≤ t ∧ t < a+3 ∧ left ≤ b ∧ b+3 ≤ right ∧ b ≤ x ∧ x < b+3 := by
  let a := bottom+3*((t-bottom)/3)
  let b := min x (right-3)
  have ha : (3 : ℤ) ∣ a-bottom := ⟨(t-bottom)/3,by dsimp [a]; omega⟩
  have hb : left ≤ b ∧ b+3 ≤ right ∧ b ≤ x ∧ x < b+3 := by
    unfold b
    by_cases hh : x ≤ right-3
    · rw [min_eq_left hh]; omega
    · rw [min_eq_right (by omega)]; omega
  refine ⟨a,b,?_,?_,ha,?_,?_,hb⟩ <;> dsimp [a] <;> omega

def horizontal (t b : ℤ) : Finset (ℤ × ℤ) := {(t,b),(t,b+1),(t,b+2)}
def vertical (a x : ℤ) : Finset (ℤ × ℤ) := {(a,x),(a+1,x),(a+2,x)}

theorem flip_square_local (a b t x : ℤ) (ht : a ≤ t ∧ t < a+3)
    (hx : b ≤ x ∧ x < b+3) :
    (t,x) ∈ horizontal t b ∧ (t,x) ∈ vertical a x ∧ horizontal t b ≠ vertical a x := by
  have hdiff : ¬ (t,b) ∈ vertical a x ∨ ¬ (t,b+1) ∈ vertical a x := by
    simp [vertical, Prod.mk.injEq]
    omega
  refine ⟨?_,?_,?_⟩
  · simp [horizontal, Prod.mk.injEq]; omega
  · simp [vertical, Prod.mk.injEq]; omega
  · intro he
    have ha : (t,b) ∈ horizontal t b := by simp [horizontal]
    have hb : (t,b+1) ∈ horizontal t b := by simp [horizontal]
    rw [he] at ha hb
    exact hdiff.elim (fun h => h ha) (fun h => h hb)

#print axioms fitting_flip_square
#print axioms flip_square_local
#print axioms twice_tri

#print axioms row_partition
#print axioms core_row_range
#print axioms block_col_width
#print axioms marked_strip_member
#print axioms bad_low_high
#print axioms at_most_one_bad
#print axioms rotated_core_dichotomy
#print axioms two_directions_of_rotated_cover

end BenzelCore
