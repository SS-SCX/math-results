import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NandakumarLayerCake

noncomputable section

variable {ι κ : Type*}

def upperCount (s : Finset ι) (w : ι → ℕ) (k : ℕ) : ℕ :=
  (s.filter (fun i => k ≤ w i)).card

def step (f : ℕ → ℝ) (k : ℕ) : ℝ := f (k+1) - f k

theorem telescope (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, step f k = f m - f 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold step
    ring

theorem point_layer (f : ℕ → ℝ) (m M : ℕ) (hm : m ≤ M) :
    f m = f 0 + ∑ k ∈ Finset.range M, (if k+1 ≤ m then step f k else 0) := by
  have hi : (Finset.range M).filter (fun k => k+1 ≤ m) = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hi, telescope]
  ring

theorem finite_layer_cake (s : Finset ι) (w : ι → ℕ) (M : ℕ) (f : ℕ → ℝ)
    (hM : ∀ i ∈ s, w i ≤ M) :
    ∑ i ∈ s, f (w i) =
      (s.card : ℝ) * f 0 + ∑ k ∈ Finset.range M, (upperCount s w (k+1) : ℝ) * step f k := by
  calc
    _ = ∑ i ∈ s, (f 0 + ∑ k ∈ Finset.range M, if k+1 ≤ w i then step f k else 0) :=
      Finset.sum_congr rfl (fun i hi => point_layer f (w i) M (hM i hi))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, upperCount]

theorem layer_compare (s : Finset ι) (t : Finset κ) (w : ι → ℕ) (u : κ → ℕ)
    (M : ℕ) (f : ℕ → ℝ)
    (hw : ∀ i ∈ s, w i ≤ M) (hu : ∀ i ∈ t, u i ≤ M)
    (hb : (s.card : ℝ) * f 0 = (t.card : ℝ) * f 0)
    (hinc : ∀ k < M, f k < f (k+1))
    (hle : ∀ k, 1 ≤ k → k ≤ M → upperCount s w k ≤ upperCount t u k) :
    (∑ i ∈ s, f (w i)) ≤ ∑ i ∈ t, f (u i) := by
  rw [finite_layer_cake s w M f hw, finite_layer_cake t u M f hu, hb]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hstep : 0 ≤ step f k := (sub_pos.mpr (hinc k hk')).le
  apply mul_le_mul_of_nonneg_right _ hstep
  exact_mod_cast hle (k+1) (by omega) (by omega)

theorem layer_compare_strict_of_count (s : Finset ι) (t : Finset κ) (w : ι → ℕ)
    (u : κ → ℕ) (M : ℕ) (f : ℕ → ℝ)
    (hw : ∀ i ∈ s, w i ≤ M) (hu : ∀ i ∈ t, u i ≤ M)
    (hb : (s.card : ℝ) * f 0 = (t.card : ℝ) * f 0)
    (hinc : ∀ k < M, f k < f (k+1))
    (hle : ∀ k, 1 ≤ k → k ≤ M → upperCount s w k ≤ upperCount t u k)
    (hs : ∃ k, 1 ≤ k ∧ k ≤ M ∧ upperCount s w k < upperCount t u k) :
    (∑ i ∈ s, f (w i)) < ∑ i ∈ t, f (u i) := by
  rw [finite_layer_cake s w M f hw, finite_layer_cake t u M f hu, hb]
  apply add_lt_add_left
  apply Finset.sum_lt_sum
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr (hinc k hk')).le
    exact_mod_cast hle (k+1) (by omega) (by omega)
  · obtain ⟨j, hj1, hjM, hjlt⟩ := hs
    have h := show j-1 < M by omega
    have hj : j-1+1 = j := by omega
    refine ⟨j-1, Finset.mem_range.mpr h, ?_⟩
    apply mul_lt_mul_of_pos_right _ (sub_pos.mpr (hinc (j-1) h))
    rw [hj]
    exact_mod_cast hjlt

theorem layer_compare_eq_iff (s : Finset ι) (t : Finset κ) (w : ι → ℕ)
    (u : κ → ℕ) (M : ℕ) (f : ℕ → ℝ)
    (hw : ∀ i ∈ s, w i ≤ M) (hu : ∀ i ∈ t, u i ≤ M)
    (hb : (s.card : ℝ) * f 0 = (t.card : ℝ) * f 0)
    (hinc : ∀ k < M, f k < f (k+1))
    (hle : ∀ k, 1 ≤ k → k ≤ M → upperCount s w k ≤ upperCount t u k) :
    (∑ i ∈ s, f (w i)) = (∑ i ∈ t, f (u i)) ↔
      ∀ k, 1 ≤ k → k ≤ M → upperCount s w k = upperCount t u k := by
  constructor
  · intro he k hk1 hkM
    by_contra hne
    exact (layer_compare_strict_of_count s t w u M f hw hu hb hinc hle
      ⟨k, hk1, hkM, lt_of_le_of_ne (hle k hk1 hkM) hne⟩).ne he
  · intro hh
    rw [finite_layer_cake s w M f hw, finite_layer_cake t u M f hu, hb]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hh (k+1) (by omega) (by omega)]

def pathEdges (n : ℕ) : Finset ℕ := Finset.Icc 1 (n-1)

def pathWeight (n i : ℕ) : ℕ := min i (n-i)

theorem path_card (n : ℕ) : (pathEdges n).card = n-1 := by
  simp [pathEdges, Nat.card_Icc]

theorem path_weight_bounded (n i : ℕ) (_hi : i ∈ pathEdges n) :
    pathWeight n i ≤ n/2 := by
  unfold pathWeight
  omega

theorem path_threshold_interval (n k : ℕ) (hk1 : 1 ≤ k) :
    (pathEdges n).filter (fun i => k ≤ pathWeight n i) = Finset.Icc k (n-k) := by
  ext i
  simp only [pathEdges, Finset.mem_filter, Finset.mem_Icc, pathWeight, le_min_iff]
  omega

theorem path_upper_count (n k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ n/2) :
    upperCount (pathEdges n) (pathWeight n) k = n-2*k+1 := by
  rw [upperCount, path_threshold_interval n k hk1, Nat.card_Icc]
  omega

theorem path_layer_endpoint (n : ℕ) (s : Finset ι) (w : ι → ℕ) (f : ℕ → ℝ)
    (hw : ∀ i ∈ s, w i ≤ n/2)
    (hb : (s.card : ℝ) * f 0 = ((n-1 : ℕ) : ℝ) * f 0)
    (hinc : ∀ k < n/2, f k < f (k+1))
    (hle : ∀ k, 1 ≤ k → k ≤ n/2 → upperCount s w k ≤ n-2*k+1) :
    ((∑ i ∈ s, f (w i)) ≤ ∑ i ∈ pathEdges n, f (pathWeight n i)) ∧
    ((∑ i ∈ s, f (w i)) = (∑ i ∈ pathEdges n, f (pathWeight n i)) ↔
      ∀ k, 1 ≤ k → k ≤ n/2 → upperCount s w k = n-2*k+1) := by
  have hbase : (s.card : ℝ) * f 0 = ((pathEdges n).card : ℝ) * f 0 := by
    rw [path_card]; exact hb
  have hp : ∀ i ∈ pathEdges n, pathWeight n i ≤ n/2 := path_weight_bounded n
  have hcompare : ∀ k, 1 ≤ k → k ≤ n/2 →
      upperCount s w k ≤ upperCount (pathEdges n) (pathWeight n) k := by
    intro k hk1 hkM
    rw [path_upper_count n k hk1 hkM]
    exact hle k hk1 hkM
  refine ⟨layer_compare s (pathEdges n) w (pathWeight n) (n/2) f hw hp hbase hinc hcompare, ?_⟩
  rw [layer_compare_eq_iff s (pathEdges n) w (pathWeight n) (n/2) f hw hp hbase hinc hcompare]
  constructor <;> intro hall k hk1 hkM <;> simpa [path_upper_count n k hk1 hkM] using hall k hk1 hkM

theorem stretch_defect (a b x y : ℝ) :
    a^2 * (x^2 + y^2) - ((a*x)^2 + (b*y)^2) = (a-b)*(a+b)*y^2 := by ring

theorem major_axis_stretch (a b x y : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    Real.sqrt ((a*x)^2 + (b*y)^2) ≤ a * Real.sqrt (x^2+y^2) ∧
    (Real.sqrt ((a*x)^2 + (b*y)^2) = a * Real.sqrt (x^2+y^2) ↔ a = b ∨ y = 0) := by
  have ha : 0 ≤ a := hb.trans hab
  have hmul : Real.sqrt (a^2 * (x^2+y^2)) = a * Real.sqrt (x^2+y^2) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_nonneg ha]
  rw [← hmul]
  have hle : (a*x)^2 + (b*y)^2 ≤ a^2 * (x^2+y^2) := by
    apply sub_nonneg.mp
    rw [stretch_defect]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)) (sq_nonneg y)
  refine ⟨Real.sqrt_le_sqrt hle, ?_⟩
  constructor
  · intro he
    have hsq := congrArg (fun z : ℝ => z^2) he
    simp only [Real.sq_sqrt (by positivity : 0 ≤ (a*x)^2+(b*y)^2),
      Real.sq_sqrt (by positivity : 0 ≤ a^2*(x^2+y^2))] at hsq
    have hz : (a-b)*(a+b)*y^2 = 0 := by rw [← stretch_defect, hsq, sub_self]
    rcases mul_eq_zero.mp hz with h0 | hy
    · rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · left; linarith
    · exact Or.inr (pow_eq_zero hy)
  · rintro (rfl | rfl)
    · congr 1; ring
    · congr 1; ring


theorem major_axis_stretch_sum (s : Finset ι) (X Y : ι → ℝ) (a b : ℝ)
    (hb : 0 ≤ b) (hab : b ≤ a) :
    (∑ i ∈ s, Real.sqrt ((a*X i)^2 + (b*Y i)^2)) ≤
      a * ∑ i ∈ s, Real.sqrt ((X i)^2+(Y i)^2) ∧
    ((∑ i ∈ s, Real.sqrt ((a*X i)^2 + (b*Y i)^2)) =
      a * ∑ i ∈ s, Real.sqrt ((X i)^2+(Y i)^2) ↔
      a = b ∨ ∀ i ∈ s, Y i = 0) := by
  simp only [Finset.mul_sum]
  have hpoint (i : ι) := major_axis_stretch a b (X i) (Y i) hb hab
  refine ⟨Finset.sum_le_sum (fun i _ => (hpoint i).1), ?_⟩
  constructor
  · intro he
    by_cases h : a = b
    · exact Or.inl h
    · right
      intro i hi
      by_contra hy
      have hs := Finset.sum_lt_sum (fun j (_ : j ∈ s) => (hpoint j).1)
        ⟨i, hi, lt_of_le_of_ne (hpoint i).1 (fun he' => ((hpoint i).2.mp he').elim h hy)⟩
      exact hs.ne he
  · intro h
    exact Finset.sum_congr rfl (fun i hi => (hpoint i).2.mpr (h.imp id (fun hall => hall i hi)))

#print axioms point_layer
#print axioms finite_layer_cake
#print axioms layer_compare
#print axioms layer_compare_strict_of_count
#print axioms layer_compare_eq_iff
#print axioms path_threshold_interval
#print axioms path_upper_count
#print axioms path_layer_endpoint
#print axioms major_axis_stretch
#print axioms major_axis_stretch_sum

end

end NandakumarLayerCake
