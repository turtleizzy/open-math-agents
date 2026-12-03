import Mathlib.Tactic

/-! Arithmetic in the rotation-orbit bound for pure monomial sections. -/

namespace ThreeCubesResearch.MonomialRotationOrders

/-- The forbidden conjugate represented by q−v. -/
def noSmallTwo (q : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 3 * v ≤ q → v % 3 = 2 → ¬ v.Coprime q

private theorem witness (k v a b : ℕ) (hv : 0 < v) (hsize : v ≤ 2*k)
    (hmod : v % 6 = 5) (hb : b ∣ 36) (heq : 6*k = b+a*v) :
    ¬ noSmallTwo (6*k) := by
  intro avoid
  have h6 : v.Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm v 6, Nat.gcd_rec 6 v, hmod]
    decide
  have h36 : v.Coprime 36 := h6.pow_right 2
  have hc : v.Coprime (6*k) := by
    rw [heq, Nat.coprime_add_mul_right_right]
    exact h36.of_dvd_right hb
  exact avoid v hv (by omega) (by omega) hc

theorem divisible_three_cases {q : ℕ} (hq : 0 < q) (h3 : 3 ∣ q) (avoid : noSmallTwo q) :
    q = 3 ∨ q = 6 ∨ q = 12 ∨ q = 30 := by
  by_contra! excluded
  by_cases h2 : 2 ∣ q
  · obtain ⟨k, rfl⟩ : 6 ∣ q := by omega
    by_cases r0 : k % 3 = 0
    · exact witness k (2*k-1) 3 3 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
    by_cases r1 : k % 3 = 1
    · exact witness k (2*k-3) 3 9 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
    by_cases even : k % 2 = 0
    · exact witness k (k-3) 6 18 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
    · exact witness k (k-6) 6 36 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
  · have hab : (2 : ℕ).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 2 q, show q % 2 = 1 by omega]
      decide
    exact avoid 2 (by decide) (by omega) (by decide) hab

/-- If every primitive numerator occurs, the numerator q−1 suffices. -/
theorem full_orbit_cases {q : ℕ} (hq : 1 < q)
    (h : ∀ a : ℕ, a < q → a.Coprime q → 3*a < 2*q) : q = 2 := by
  have hc : (q-1).Coprime q := by
    rw [show q = (q-1)+1 from by omega]
    simp
  have key := h (q-1) (by omega) hc
  omega

#print axioms divisible_three_cases
#print axioms full_orbit_cases

end ThreeCubesResearch.MonomialRotationOrders
