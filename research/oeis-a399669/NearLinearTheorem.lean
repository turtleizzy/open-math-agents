import ScaledGrowth
import EveryClassCounts

namespace A399669

/-- Each progression contains arbitrarily distant indices with more than
n^(s/(s+1)) new prime summands in the Goldbach partitions of 2n+2. -/
theorem near_linear_every_class (s m a B : ℕ) (hm : 0 < m) :
    ∃ n > B, n ≡ a [MOD m] ∧ n^s < (counts n).card^(s+1) := by
  let U := 2^(2*s+2)
  have hU : 2 ≤ U := by
    change 2^1 ≤ 2^(2*s+2)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have gap : (2*U)^(s+1+s) < U^(2*(s+1)) := by
    have hlt : 2^(s+1+s) < U := by
      dsimp [U]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [show 2*(s+1)=s+1+s+1 by omega, pow_succ, mul_pow]
    rw [Nat.mul_comm (U^(s+1+s)) U]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  apply power_every_class_of_prime_growth s (s+1) U (2*U) (by omega) hU (by omega) gap _ m a B hm
  intro q residue C hq hc
  exact prime_growth_general U q residue C hU hq hc

end A399669

#print axioms A399669.near_linear_every_class
