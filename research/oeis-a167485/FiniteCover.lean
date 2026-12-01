import FiniteBridge
import Startup

namespace A167485
open OMA.S_oeis_a167485

/-- The four certified prime intervals join the startup range to the first
asymptotic interval. -/
theorem finite_initial_cover {n : ℕ} (hn : n ≤ 2^256+1) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  by_cases h : n ≤ 11614
  · exact startup h h2 h5
  · exact supported_initial (by omega : 0 < n) (finite_bridge_cover (by omega) hn)

end A167485

#print axioms A167485.finite_initial_cover
