import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option maxHeartbeats 1200000

open Set
namespace JiangAntichainTail
noncomputable section

def fall (n : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => fall n k * (n-(k:ℝ))

def c0 (n : ℝ) : ℝ := 362880*fall n 0
def c1 (n : ℝ) : ℝ := 3265920*fall n 1
def c2 (n : ℝ) : ℝ := 3265920*fall n 1 + 8164800*fall n 2
def c3 (n : ℝ) : ℝ := 362880*fall n 1 + 11975040*fall n 2 + 9011520*fall n 3
def c4 (n : ℝ) : ℝ := 4173120*fall n 2 + 14575680*fall n 3 + 5201280*fall n 4
def c5 (n : ℝ) : ℝ := 362880*fall n 2 + 6531840*fall n 3 + 8164800*fall n 4 + 1693440*fall n 5
def c6 (n : ℝ) : ℝ := 907200*fall n 3 + 3674160*fall n 4 + 2346624*fall n 5 + 318528*fall n 6
def c7 (n : ℝ) : ℝ := 60480*fall n 3 + 574560*fall n 4 + 922320*fall n 5 + 354816*fall n 6 + 33984*fall n 7
def c8 (n : ℝ) : ℝ := 30240*fall n 4 + 117936*fall n 5 + 102816*fall n 6 + 26496*fall n 7 + 1890*fall n 8
def c9 (n : ℝ) : ℝ := 3024*fall n 5 + 7056*fall n 6 + 4032*fall n 7 + 756*fall n 8 + 42*fall n 9

/-- 9! times the explicit table polynomial in the ordinary evaluation variable. -/
def A (n z : ℝ) : ℝ :=
  c0 n*z^0 + c1 n*z^1 + c2 n*z^2 + c3 n*z^3 + c4 n*z^4 + c5 n*z^5 + c6 n*z^6 + c7 n*z^7 + c8 n*z^8 + c9 n*z^9

/-- 9! times the polynomial after evaluating at -t/n and clearing n^9. -/
def F (n t : ℝ) : ℝ :=
  c0 n*(-t)^0*n^9 + c1 n*(-t)^1*n^8 + c2 n*(-t)^2*n^7 + c3 n*(-t)^3*n^6 + c4 n*(-t)^4*n^5 + c5 n*(-t)^5*n^4 + c6 n*(-t)^6*n^3 + c7 n*(-t)^7*n^2 + c8 n*(-t)^8*n^1 + c9 n*(-t)^9*n^0

theorem exact_normalization (n t : ℝ) (hn : n ≠ 0) :
    F n t = n^9 * A n (-t/n) := by
  unfold F A
  field_simp
  ring

theorem F_zero_probe (n : ℝ) (hn : 100 ≤ n) : 0 < F n 0 := by
  have hp : 0 < n := by linarith
  norm_num [F, c0, fall]
  positivity

def shift (n : ℝ) : ℝ := n-100

theorem cert1 (n : ℝ) :
    (-2^9 : ℝ)*F n (1/2) = 40900369757890228398489600*(shift n)^0 + 3673585777472686441797696*(shift n)^1 + 146646163208840606436528*(shift n)^2 + 3414822260038340609784*(shift n)^3 + 51118730509685184612*(shift n)^4 + 510153462454623750*(shift n)^5 + 3394145360356632*(shift n)^6 + 14516923511196*(shift n)^7 + 36218929428*(shift n)^8 + 40161894*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe1 (n : ℝ) (hn : 100 ≤ n) : F n (1/2) < 0 := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (-2^9 : ℝ)*F n (1/2) := by
    rw [cert1]
    positivity
  linarith only [hp]

theorem cert2 (n : ℝ) :
    (1^9 : ℝ)*F n (1) = 46505481156790295270400*(shift n)^0 + 4164834226068353277504*(shift n)^1 + 165770267005120336848*(shift n)^2 + 3848843091672501936*(shift n)^3 + 57446835178267836*(shift n)^4 + 571621570914744*(shift n)^5 + 3791907288792*(shift n)^6 + 16170339744*(shift n)^7 + 40224924*(shift n)^8 + 44472*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe2 (n : ℝ) (hn : 100 ≤ n) : 0 < F n (1) := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (1^9 : ℝ)*F n (1) := by
    rw [cert2]
    positivity
  exact (mul_pos_iff_of_pos_left (show (0:ℝ) < 1^9 by norm_num)).mp hp

theorem cert3 (n : ℝ) :
    (-1^9 : ℝ)*F n (2) = 80065605589830578995200*(shift n)^0 + 7136663183099691466752*(shift n)^1 + 282717245368924397568*(shift n)^2 + 6533060010658142208*(shift n)^3 + 97047859962912768*(shift n)^4 + 961068972455424*(shift n)^5 + 6344866225152*(shift n)^6 + 26927465472*(shift n)^7 + 66661632*(shift n)^8 + 73344*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe3 (n : ℝ) (hn : 100 ≤ n) : F n (2) < 0 := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (-1^9 : ℝ)*F n (2) := by
    rw [cert3]
    positivity
  linarith only [hp]

theorem cert4 (n : ℝ) :
    (20^9 : ℝ)*F n (57/20) = 210190641655022361896413132800*(shift n)^0 + 3066887462812873223926884136128*(shift n)^1 + 229029086717821028677297783248*(shift n)^2 + 7474041803530875274337968632*(shift n)^3 + 138959634992786745293290428*(shift n)^4 + 1608764173414530827612526*(shift n)^5 + 11868501526736662797192*(shift n)^6 + 54450522928575018828*(shift n)^7 + 141918245109837612*(shift n)^8 + 160723958118606*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe4 (n : ℝ) (hn : 100 ≤ n) : 0 < F n (57/20) := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (20^9 : ℝ)*F n (57/20) := by
    rw [cert4]
    positivity
  exact (mul_pos_iff_of_pos_left (show (0:ℝ) < 20^9 by norm_num)).mp hp

theorem cert5 (n : ℝ) :
    (-1^9 : ℝ)*F n (4) = 655688000293938030182400*(shift n)^0 + 58532437700933345869824*(shift n)^1 + 2321961872314890977280*(shift n)^2 + 53724456755714850816*(shift n)^3 + 798997110231269376*(shift n)^4 + 7920798306140160*(shift n)^5 + 52341160919040*(shift n)^6 + 222317789184*(shift n)^7 + 550761984*(shift n)^8 + 606336*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe5 (n : ℝ) (hn : 100 ≤ n) : F n (4) < 0 := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (-1^9 : ℝ)*F n (4) := by
    rw [cert5]
    positivity
  linarith only [hp]

theorem cert6 (n : ℝ) :
    (1^9 : ℝ)*F n (7) = 1525282236495789570892800*(shift n)^0 + 133555026420845473768128*(shift n)^1 + 5185327232539868751792*(shift n)^2 + 117160061925290862912*(shift n)^3 + 1697643384310840932*(shift n)^4 + 16358563099729116*(shift n)^5 + 104820285652488*(shift n)^6 + 430643317608*(shift n)^7 + 1029258468*(shift n)^8 + 1090236*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe6 (n : ℝ) (hn : 100 ≤ n) : 0 < F n (7) := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (1^9 : ℝ)*F n (7) := by
    rw [cert6]
    positivity
  exact (mul_pos_iff_of_pos_left (show (0:ℝ) < 1^9 by norm_num)).mp hp

theorem cert7 (n : ℝ) :
    (-1^9 : ℝ)*F n (8) = 593206461822946561228800*(shift n)^0 + 60670545373096405106688*(shift n)^1 + 2682818135704568070144*(shift n)^2 + 67708112747051876352*(shift n)^3 + 1078705093255888896*(shift n)^4 + 11276761699123200*(shift n)^5 + 77466998439936*(shift n)^6 + 337484095488*(shift n)^7 + 846273024*(shift n)^8 + 930432*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe7 (n : ℝ) (hn : 100 ≤ n) : F n (8) < 0 := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (-1^9 : ℝ)*F n (8) := by
    rw [cert7]
    positivity
  linarith only [hp]

theorem cert8 (n : ℝ) :
    (1^9 : ℝ)*F n (10) = 90257806050854400000000000*(shift n)^0 + 8499721466957184000000000*(shift n)^1 + 355267218313526400000000*(shift n)^2 + 8650590186948000000000*(shift n)^3 + 135233133106176000000*(shift n)^4 + 1407567076776000000*(shift n)^5 + 9754611753600000*(shift n)^6 + 43402677120000*(shift n)^7 + 112510944000*(shift n)^8 + 129463680*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe8 (n : ℝ) (hn : 100 ≤ n) : 0 < F n (10) := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (1^9 : ℝ)*F n (10) := by
    rw [cert8]
    positivity
  exact (mul_pos_iff_of_pos_left (show (0:ℝ) < 1^9 by norm_num)).mp hp

theorem cert9 (n : ℝ) :
    (-1^9 : ℝ)*F n (20) = 543661469300765491200000000000*(shift n)^0 + 51894449820088860672000000000*(shift n)^1 + 2198957908095900057600000000*(shift n)^2 + 54293462491145625600000000*(shift n)^3 + 860873172573689856000000*(shift n)^4 + 9091011600728064000000*(shift n)^5 + 63942629051750400000*(shift n)^6 + 288869404170240000*(shift n)^7 + 760619943360000*(shift n)^8 + 889422395520*(shift n)^9 := by
  simp only [F, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fall, shift, Nat.cast_succ, Nat.cast_zero]
  ring

theorem probe9 (n : ℝ) (hn : 100 ≤ n) : F n (20) < 0 := by
  have ht : 0 ≤ shift n := sub_nonneg.mpr hn
  have hp : 0 < (-1^9 : ℝ)*F n (20) := by
    rw [cert9]
    positivity
  linarith only [hp]


def probe : Fin 10 → ℝ := ![0, 1/2, 1, 2, 57/20, 4, 7, 8, 10, 20]

theorem probe_strictMono : StrictMono probe := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change (0:ℝ) < (1/2:ℝ)
    norm_num
  · change (1/2:ℝ) < (1:ℝ)
    norm_num
  · change (1:ℝ) < (2:ℝ)
    norm_num
  · change (2:ℝ) < (57/20:ℝ)
    norm_num
  · change (57/20:ℝ) < (4:ℝ)
    norm_num
  · change (4:ℝ) < (7:ℝ)
    norm_num
  · change (7:ℝ) < (8:ℝ)
    norm_num
  · change (8:ℝ) < (10:ℝ)
    norm_num
  · change (10:ℝ) < (20:ℝ)
    norm_num

theorem F_continuous (n : ℝ) : Continuous (F n) := by
  unfold F
  fun_prop

theorem continuous_cross (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a < b)
    (hs : (0 < f a ∧ f b < 0) ∨ (f a < 0 ∧ 0 < f b)) :
    ∃ t ∈ Ioo a b, f t = 0 := by
  have h : (0:ℝ) ∈ f '' Icc a b := by
    rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le,ha.le⟩
    · exact intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le,hb.le⟩
  obtain ⟨t,ht,hroot⟩ := h
  have han : f a ≠ 0 := by rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩; exact ha.ne'; exact ha.ne
  have hbn : f b ≠ 0 := by rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩; exact hb.ne; exact hb.ne'
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩,hroot⟩
  · rintro rfl
    exact han hroot
  · rintro rfl
    exact hbn hroot

theorem nine_intervals (n : ℝ) (hn : 100 ≤ n) (i : Fin 9) :
    ∃ t ∈ Ioo (probe i.castSucc) (probe i.succ), F n t = 0 := by
  apply continuous_cross (F n) (F_continuous n) _ _ (probe_strictMono (Fin.castSucc_lt_succ i))
  fin_cases i
  · exact Or.inl ⟨F_zero_probe n hn,probe1 n hn⟩
  · exact Or.inr ⟨probe1 n hn,probe2 n hn⟩
  · exact Or.inl ⟨probe2 n hn,probe3 n hn⟩
  · exact Or.inr ⟨probe3 n hn,probe4 n hn⟩
  · exact Or.inl ⟨probe4 n hn,probe5 n hn⟩
  · exact Or.inr ⟨probe5 n hn,probe6 n hn⟩
  · exact Or.inl ⟨probe6 n hn,probe7 n hn⟩
  · exact Or.inr ⟨probe7 n hn,probe8 n hn⟩
  · exact Or.inl ⟨probe8 n hn,probe9 n hn⟩

theorem nine_distinct_negative_model_roots (n : ℝ) (hn : 100 ≤ n) :
    ∃ z : Fin 9 → ℝ, Function.Injective z ∧ ∀ i, z i < 0 ∧ A n (z i) = 0 := by
  classical
  choose t ht hr using nine_intervals n hn
  have hp : 0 < n := by linarith
  have hm : StrictMono t := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      exact Nat.succ_le_of_lt hij
    calc
      t i < probe i.succ := (ht i).2
      _ ≤ probe j.castSucc := probe_strictMono.monotone hij'
      _ < t j := (ht j).1
  refine ⟨fun i => -(t i)/n, ?_, ?_⟩
  · intro i j he
    apply hm.injective
    have h := congrArg (fun r : ℝ => r*n) he
    dsimp at h
    rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at h
    linarith only [h]
  · intro i
    have hzero : probe 0 = 0 := rfl
    have hle := probe_strictMono.monotone (Fin.zero_le i.castSucc)
    have hpos : 0 < t i := by
      rw [hzero] at hle
      exact hle.trans_lt (ht i).1
    constructor
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hp
    · have hh := hr i
      rw [exact_normalization n (t i) hp.ne'] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hp.ne')

#print axioms exact_normalization
#print axioms F_zero_probe
#print axioms cert1
#print axioms probe1
#print axioms cert2
#print axioms probe2
#print axioms cert3
#print axioms probe3
#print axioms cert4
#print axioms probe4
#print axioms cert5
#print axioms probe5
#print axioms cert6
#print axioms probe6
#print axioms cert7
#print axioms probe7
#print axioms cert8
#print axioms probe8
#print axioms cert9
#print axioms probe9
#print axioms probe_strictMono
#print axioms continuous_cross
#print axioms nine_intervals
#print axioms nine_distinct_negative_model_roots

end
end JiangAntichainTail
