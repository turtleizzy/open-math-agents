import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic

/-! A bit sieve whose geometric progressions are assembled by doubling. The
kernel evaluates it using integer bit operations, and its specification covers
every prime and every composite in the selected interval. -/
namespace GoldbachFinite

def spread (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let lower := spread d k
    lower ||| (lower <<< (d*2^k))

theorem spread_spec {d : ℕ} (hd : 0<d) (k i : ℕ) :
    (spread d k).testBit i = true ↔ d ∣ i ∧ i < d*2^k := by
  induction k generalizing i with
  | zero =>
    simp only [spread, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, Nat.mul_one]
    constructor
    · rintro rfl; exact ⟨dvd_zero _,hd⟩
    · rintro ⟨hdi,hi⟩
      by_contra h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdi
      omega
  | succ k ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← Nat.mul_assoc]
    have hdw : d ∣ d*2^k := dvd_mul_right _ _
    by_cases h : d*2^k ≤ i
    · rw [Nat.dvd_sub_iff_left h hdw]
      omega
    · omega

def compositeRow (N d : ℕ) : ℕ := spread d ((N/d).log2+1) <<< (2*d)

lemma composite_row_spec {N d i : ℕ} (hd : 0<d) (hi : i≤N) :
    (compositeRow N d).testBit i = true ↔ d ∣ i ∧ d < i := by
  simp only [compositeRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    spread_spec hd]
  have hlen : N < d * 2^((N/d).log2+1) := by
    have hlt := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := N/d))
    simpa [mul_comm] using hlt
  constructor
  · rintro ⟨hle,hdi,_⟩
    exact ⟨(Nat.dvd_sub_iff_left hle (dvd_mul_left _ _)).mp hdi,by omega⟩
  · rintro ⟨hdi,hlt⟩
    obtain ⟨a,ha⟩ := hdi
    have ha2 : 2≤a := by
      by_contra h
      interval_cases a <;> simp_all
    have hm : 2*d≤ i := by rw [ha,mul_comm]; exact Nat.mul_le_mul_left _ ha2
    exact ⟨hm,(Nat.dvd_sub_iff_left hm (dvd_mul_left _ _)).mpr ⟨_,ha⟩,by omega⟩

def compositeBits (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => compositeBits N j ||| compositeRow N (j+2)

theorem composite_bits_spec {N i : ℕ} (hi : i≤N) (j : ℕ) :
    (compositeBits N j).testBit i = true ↔ ∃ d, 2≤d ∧ d≤j+1 ∧ d ∣ i ∧ d< i := by
  induction j with
  | zero => simp [compositeBits]; omega
  | succ j ih =>
    rw [compositeBits, Nat.testBit_or, Bool.or_eq_true, ih, composite_row_spec (by omega) hi]
    constructor
    · rintro (⟨d,hd,hj,hdi,hlt⟩ | ⟨hdi,hlt⟩)
      · exact ⟨d,hd,by omega,hdi,hlt⟩
      · exact ⟨j+2,by omega,by omega,hdi,hlt⟩
    · rintro ⟨d,hd,hj,hdi,hlt⟩
      by_cases h : d≤j+1
      · exact Or.inl ⟨d,hd,h,hdi,hlt⟩
      · have := (show d=j+2 by omega)
        subst d
        exact Or.inr ⟨hdi,hlt⟩

def primeTest (sieve i : ℕ) : Bool := decide (2≤ i) && !(sieve.testBit i)

def sieve (N : ℕ) := compositeBits N (N.sqrt-1)

theorem prime_test_spec {N i : ℕ} (hi : i≤N) : primeTest (sieve N) i = true ↔ i.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hi2,hb⟩
    apply Nat.prime_def_le_sqrt.mpr ⟨hi2,?_⟩
    intro d hd hds hdi
    have hlt : d< i := lt_of_le_of_lt hds (Nat.sqrt_lt_self (by omega))
    have hN := Nat.sqrt_le_sqrt hi
    have hfound := (composite_bits_spec hi (N.sqrt-1)).mpr
      ⟨d,hd,by omega,hdi,hlt⟩
    simp [sieve,hfound] at hb
  · intro hp
    refine ⟨hp.two_le,?_⟩
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨d,hd,_,hdi,hlt⟩ := (composite_bits_spec hi (N.sqrt-1)).mp h
    rcases (Nat.dvd_prime hp).mp hdi with h1 | h2 <;> omega

#print axioms GoldbachFinite.prime_test_spec
end GoldbachFinite
