import SmoothPrimeCancellationMass

namespace ThreeCubesResearch.SmoothPrimeCancellation
open CancellationCounts
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem rows_thirteen (n : ℤ) :
    primitiveRows 13 n =
      ([108,252,135,135,135,252,135,135,252,135,135,135,252] : List ℕ)[(n%13).toNat]! := by
  rw [primitiveRows_congr (Int.mod_modEq n 13).symm]
  have nonneg := Int.emod_nonneg n (by decide : (13:ℤ)≠0)
  have lt := Int.emod_lt_of_pos n (by decide : (0:ℤ)<13)
  generalize n%13=a at *
  interval_cases a <;> decide +kernel

theorem thirteen_bound (n : ℤ) : primitiveRows 13 0 ≤ 2*primitiveRows 13 n := by
  rw [rows_thirteen 0,rows_thirteen n]
  have nonneg := Int.emod_nonneg n (by decide : (13:ℤ)≠0)
  have lt := Int.emod_lt_of_pos n (by decide : (0:ℤ)<13)
  generalize n%13=a at *
  interval_cases a <;> decide

#print axioms rows_thirteen
#print axioms thirteen_bound
end ThreeCubesResearch.SmoothPrimeCancellation
