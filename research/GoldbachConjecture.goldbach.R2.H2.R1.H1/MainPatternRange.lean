import MainPattern

/-! The possible small-prime masks and cutoff range through one hundred million. -/

namespace OMA.GoldbachMainTerm
open Finset

def smallMasks : Finset ℕ := {2,6,10,14,22,26,30,42,66,70,78,110,130,154,182,210,286,330,390,462,546,770,858,910,1430,2002,2310,2730,4290,6006,10010,30030}

lemma gcd_mem_smallMasks {n : ℕ} (he : Even n) : n.gcd 30030 ∈ smallMasks := by
  have htwo : 2 ∣ n.gcd 30030 := Nat.dvd_gcd (even_iff_two_dvd.mp he) (by decide)
  have hg : n.gcd 30030 ∈ (30030 : ℕ).divisors := by
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n _,by decide⟩
  have hset : (30030 : ℕ).divisors.filter (fun b => 2 ∣ b) = smallMasks := by decide +kernel
  rw [← hset]
  exact mem_filter.mpr ⟨hg,htwo⟩

lemma cutoff_hundred_million {n : ℕ} (hn : 50000 < n) (hN : n ≤ 100000000) :
    58 ≤ mainCut n ∧ mainCut n ≤ 1006 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0 < q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ _ := Nat.sqrt_le' _
  have hq4' : n < (q+1)^4 := by
    calc
      n < (Nat.sqrt n+1)^2 := Nat.lt_succ_sqrt' _
      _ ≤ ((q+1)^2)^2 := by gcongr; exact Nat.lt_succ_sqrt' _
      _ = _ := by ring
  change 58 ≤ Nat.sqrt (n/q) ∧ Nat.sqrt (n/q) ≤ 1006
  constructor
  · exact (finite_cutoff_range hn (by omega)).1
  · apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt']
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    norm_num at ⊢
    by_cases h : 99 ≤ q
    · omega
    · have h3 : q^3+4*q^2+6*q+4 ≤ 98^3+4*98^2+6*98+4 := by gcongr <;> omega
      have heq : (q+1)^4 = (q^3+4*q^2+6*q+4)*q+1 := by ring
      rw [heq] at hq4'
      calc
        n ≤ (q^3+4*q^2+6*q+4)*q := by omega
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hq

#print axioms gcd_mem_smallMasks
#print axioms cutoff_hundred_million
end OMA.GoldbachMainTerm
