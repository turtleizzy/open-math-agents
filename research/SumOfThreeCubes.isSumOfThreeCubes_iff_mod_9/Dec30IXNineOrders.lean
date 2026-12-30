import Mathlib

/-! Order and degree restrictions on quadratic blocks through degree nine. -/
namespace ThreeCubesResearch.IX.Nine

/-- A zero-price law with a cubic at its outgoing end has small
enough kink order to fit the actual cubic multiplicity. -/
theorem outgoing {d u a : ℕ}
    (hd : 5 ≤ d) (hu : d ≤ 2*u) (hr : 3*u+1 ≤ a+d) (ha : a ≤ 4) :
    d = 6 ∧ u = 3 ∧ a = 4 := by
  have : d ≤ 6 := by omega
  interval_cases d <;> omega

theorem incoming {d k a : ℕ}
    (hd : 5 ≤ d) (hk : d < 2*k) (hr : 3*k ≤ a+d+1) (ha : a ≤ 4) :
    (d = 5 ∧ k = 3) ∨ (d = 7 ∧ k = 4 ∧ a = 4) := by
  have : d ≤ 7 := by omega
  interval_cases d <;> omega

/-- For a cubic with actual degree bound nine, full inheritance
applies whenever the left X-order consumes the entire power e.
It also applies when the right Y-order does. -/
theorem cubic_cap {d s e : ℕ} (hd : d ≤ 9) (hs : s ≤ 9)
    (hdeg : 3*e ≤ d+s-1)
    (ht : d ≤ 2*e)
    (hx : 2*e ≤ d+1 → e ≤ 4)
    (side : d = 6 ∨ s = 5 ∨ s = 7) :
    e ≤ 4 ∧ d ≤ 8 := by omega

/-- At a block end of type quadratic to cubic, the X-order at
the beginning of the run is at most one. The incoming change
comes from a zero-price predecessor. -/
theorem last_index {d j a e : ℕ}
    (hd : d ≤ 8) (he : 4 ≤ e) (hc : e ≤ d-1)
    (hj : 2*j < d) (ha : 3 ≤ a) (hx : a+j ≤ e)
    (hk : a > j → e+j ≤ d-1) (hz : e = d-1 → j = 0)
    (h7 : d = 7 → 5 ≤ e) (h8 : d = 8 → 7 ≤ e) :
    j ≤ 1 ∧ (d = 8 → j = 0) := by omega

theorem terminal {d u e k c j s : ℕ}
    (hd : d = 5 ∨ d = 7) (hu : d ≤ 2*u)
    (hk : 3*u+1 ≤ k+d) (he : k ≤ e) (hc : e ≤ d)
    (h1 : k+2*c ≤ d) (h2 : k+2*j ≤ s-1) (hs : s ≤ 9) (hs' : 1 ≤ s) :
    c = 0 ∧ j ≤ 1 ∧ 2 ≤ 2*u+1-d ∧
    ((d = 5 ∧ e = 5 ∧ k = 5 ∧ u = 3) ∨
     (d = 7 ∧ 6 ≤ e ∧ 6 ≤ k ∧ u = 4)) := by omega

theorem zero_after_inactive {k s : ℕ} (hs : s ≤ 9) (hk : 6 ≤ k)
    (hin : 3*k ≤ k+s+1) : False := by omega

theorem rise {d s j : ℕ} (hd : 7 ≤ d) (hs : s ≤ 9)
    (h : d+2*j ≤ s-1) : d < s ∧ j = 0 := by omega

#print axioms outgoing
#print axioms incoming
#print axioms cubic_cap
#print axioms last_index
#print axioms terminal
#print axioms zero_after_inactive
#print axioms rise

end ThreeCubesResearch.IX.Nine
