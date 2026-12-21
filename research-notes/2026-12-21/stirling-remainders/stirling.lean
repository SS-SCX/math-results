import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace KrasniqiElementary

def lcmPrefix (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

theorem one_dvd_prefix (d n : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) : d ∣ lcmPrefix n := by
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hd,hn⟩)

theorem prefix_dvd_factorial (n : ℕ) : lcmPrefix n ∣ n.factorial := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
  exact Nat.dvd_factorial hi1 hin

theorem prefix_pos (n : ℕ) : 0 < lcmPrefix n :=
  Nat.pos_of_dvd_of_pos (prefix_dvd_factorial n) (Nat.factorial_pos _)

theorem prefix_mono_dvd (m n : ℕ) (h : m ≤ n) : lcmPrefix m ∣ lcmPrefix n := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  exact one_dvd_prefix i n h₁ (h₂.trans h)

theorem prime_dvd_choose_of_new_power (p e r : ℕ) (hp : p.Prime)
    (hlo : r < p^e) (hhi : p^e ≤ 2*r) : p ∣ (2*r).choose r := by
  have hpow : 0 < p^e := Nat.pow_pos hp.pos
  have hr : 0 < r := by omega
  have he : 1 ≤ e := by
    by_contra! h
    have he0 : e = 0 := by omega
    simp [he0] at hlo
    omega
  have hlog := Nat.le_log_of_pow_le hp.one_lt hhi
  have hkn : r ≤ 2*r := by omega
  letI : Fact p.Prime := ⟨hp⟩
  have hv : 0 < padicValNat p ((2*r).choose r) := by
    rw [padicValNat_choose hkn (Nat.lt_succ_self (Nat.log p (2*r)))]
    apply Finset.card_pos.mpr
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, Nat.lt_succ_of_le hlog⟩, ?_⟩⟩
    rw [show 2*r-r = r by omega, Nat.mod_eq_of_lt hlo]
    omega
  have hh := (hp.pow_dvd_iff_le_factorization (k:=1) (Nat.choose_pos hkn).ne').2
    (by simpa only [Nat.factorization_def _ hp] using hv)
  simpa only [pow_one] using hh

theorem prefix_doubling_dvd (r : ℕ) :
    lcmPrefix (2*r) ∣ lcmPrefix r * (2*r).choose r := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hd1,hd2⟩ := Finset.mem_Icc.mp hd
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hpd
  change p^e ∣ d at hpd
  have hP : p^e ≤ 2*r := (Nat.le_of_dvd (Nat.zero_lt_one.trans_le hd1) hpd).trans hd2
  by_cases hlow : p^e ≤ r
  · exact dvd_mul_of_dvd_left (one_dvd_prefix _ _ (Nat.pow_pos hp.pos) hlow) _
  · have hnew : r < p^e := lt_of_not_ge hlow
    cases e with
    | zero =>
      simp only [pow_zero] at hP hnew
      omega
    | succ k =>
      have hk : p^k ≤ r := by
        have h₂ : 2*p^k ≤ p^(k+1) := by
          rw [pow_succ]
          simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left (p^k) hp.two_le
        omega
      have hA := one_dvd_prefix _ _ (Nat.pow_pos hp.pos) hk
      have hB := prime_dvd_choose_of_new_power p (k+1) r hp hnew hP
      simpa only [pow_succ] using mul_dvd_mul hA hB

theorem choose_doubling_le (r : ℕ) : (2*r).choose r ≤ 4^r := by
  cases r with
  | zero => decide
  | succ k =>
    have h : 0 < 2 * (k+1) := by omega
    calc
      (2 * (k+1)).choose (k+1) ≤ 2^(2*(k+1)) := (Nat.choose_le_two_pow _ _ h).le
      _ = 4^(k+1) := by rw [pow_mul]; rfl

theorem prefix_doubling_le (r : ℕ) : lcmPrefix (2*r) ≤ lcmPrefix r * 4^r := by
  have h : 0 < lcmPrefix r * (2*r).choose r :=
    Nat.mul_pos (prefix_pos r) (Nat.choose_pos (by omega))
  exact (Nat.le_of_dvd h (prefix_doubling_dvd r)).trans
    (Nat.mul_le_mul_left _ (choose_doubling_le r))

theorem prefix_dyadic_sharp (j : ℕ) : lcmPrefix (2^j) ≤ 4^(2^j-1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ']
    calc
      lcmPrefix (2*2^j) ≤ lcmPrefix (2^j)*4^(2^j) := prefix_doubling_le _
      _ ≤ 4^(2^j-1)*4^(2^j) := Nat.mul_le_mul_right _ ih
      _ = 4^(2*2^j-1) := by
        rw [← pow_add]
        have hp : 0 < (2:ℕ)^j := by positivity
        congr 1
        omega

theorem prefix_dyadic_bound (j : ℕ) : lcmPrefix (2^j) ≤ 4^(2^j) :=
  (prefix_dyadic_sharp j).trans (Nat.pow_le_pow_right (by norm_num : (0:ℕ) < 4) (Nat.sub_le _ _))

theorem analytic_sign_margin (B : ℝ) (hB : 0 < B) :
    64*B-5*(1024*B)/64 = -16*B ∧ 64*B-5*(1024*B)/64 < 0 := by
  constructor <;> linarith only [hB]


theorem prime_dvd_choose_of_new_power_general (p e m n : ℕ) (hp : p.Prime)
    (hm : m < p^e) (hn : n < p^e) (hhi : p^e ≤ m+n) :
    p ∣ (m+n).choose n := by
  have he : 1 ≤ e := by
    by_contra! h
    have he0 : e = 0 := by omega
    simp [he0] at hm hn hhi
    omega
  have hlog := Nat.le_log_of_pow_le hp.one_lt hhi
  have hkn : n ≤ m+n := Nat.le_add_left _ _
  letI : Fact p.Prime := ⟨hp⟩
  have hv : 0 < padicValNat p ((m+n).choose n) := by
    rw [padicValNat_choose' (n:=m) (k:=n) (Nat.lt_succ_self (Nat.log p (m+n)))]
    apply Finset.card_pos.mpr
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, Nat.lt_succ_of_le hlog⟩,
      by rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]; omega⟩⟩
  have hh := (hp.pow_dvd_iff_le_factorization (k:=1) (Nat.choose_pos hkn).ne').2
    (by simpa only [Nat.factorization_def _ hp] using hv)
  simpa only [pow_one] using hh

theorem prefix_sum_dvd (m n : ℕ) :
    lcmPrefix (m+n) ∣ lcmPrefix (max m n)*(m+n).choose n := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hd1,hd2⟩ := Finset.mem_Icc.mp hd
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hpd
  change p^e ∣ d at hpd
  have hP := (Nat.le_of_dvd (Nat.zero_lt_one.trans_le hd1) hpd).trans hd2
  by_cases h : p^e ≤ max m n
  · exact dvd_mul_of_dvd_left (one_dvd_prefix _ _ (Nat.pow_pos hp.pos) h) _
  · have hnew : max m n < p^e := lt_of_not_ge h
    have hm := (le_max_left m n).trans_lt hnew
    have hn := (le_max_right m n).trans_lt hnew
    cases e with
    | zero => simp only [pow_zero] at hm hn hP; omega
    | succ k =>
      have h₂ : 2*p^k ≤ p^(k+1) := by
        rw [pow_succ]
        simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left (p^k) hp.two_le
      have hm' := le_max_left m n
      have hn' := le_max_right m n
      have hk : p^k ≤ max m n := by omega
      have hA := one_dvd_prefix _ _ (Nat.pow_pos hp.pos) hk
      have hB := prime_dvd_choose_of_new_power_general p (k+1) m n hp hm hn hP
      simpa only [pow_succ] using mul_dvd_mul hA hB

theorem prefix_odd_le (r : ℕ) : lcmPrefix (2*r+1) ≤ lcmPrefix (r+1)*4^r := by
  have h := prefix_sum_dvd (r+1) r
  rw [show r+1+r=2*r+1 by omega, max_eq_left (Nat.le_succ _)] at h
  have hpos : 0 < lcmPrefix (r+1)*(2*r+1).choose r :=
    Nat.mul_pos (prefix_pos (r+1)) (Nat.choose_pos (by omega))
  have hch : (2*r+1).choose r ≤ 4^r := by
    simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using Nat.choose_succ_le_two_pow (2*r) r
  exact (Nat.le_of_dvd hpos h).trans (Nat.mul_le_mul_left _ hch)

theorem prefix_all_sharp (n : ℕ) : lcmPrefix n ≤ 4^(n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    · let r := n/2
      have he : n = 2*r ∨ n = 2*r+1 := by
        dsimp [r]
        have hh := Nat.mod_add_div n 2
        omega
      have hr : 1 ≤ r := by omega
      rcases he with he|he
      · have hi := ih r (by omega)
        calc
          lcmPrefix n = lcmPrefix (2*r) := congrArg lcmPrefix he
          _ ≤ lcmPrefix r*4^r := prefix_doubling_le r
          _ ≤ 4^(r-1)*4^r := Nat.mul_le_mul_right _ hi
          _ = 4^(n-1) := by rw [← pow_add]; congr 1; omega
      · have hi := ih (r+1) (by omega)
        calc
          lcmPrefix n = lcmPrefix (2*r+1) := congrArg lcmPrefix he
          _ ≤ lcmPrefix (r+1)*4^r := prefix_odd_le r
          _ ≤ 4^(r+1-1)*4^r := Nat.mul_le_mul_right _ hi
          _ = 4^(n-1) := by rw [← pow_add]; congr 1; omega

#print axioms prime_dvd_choose_of_new_power_general
#print axioms prefix_sum_dvd
#print axioms prefix_odd_le
#print axioms prefix_all_sharp

#print axioms one_dvd_prefix
#print axioms prefix_dvd_factorial
#print axioms prefix_pos
#print axioms prefix_mono_dvd
#print axioms prime_dvd_choose_of_new_power
#print axioms prefix_doubling_dvd
#print axioms choose_doubling_le
#print axioms prefix_doubling_le
#print axioms prefix_dyadic_sharp
#print axioms prefix_dyadic_bound
#print axioms analytic_sign_margin

end KrasniqiElementary
