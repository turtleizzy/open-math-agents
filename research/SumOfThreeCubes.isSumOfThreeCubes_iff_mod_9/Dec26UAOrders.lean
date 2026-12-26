import Mathlib.Tactic

/-! Rotation orders on the sixth-root cover of a monomial pair sum. -/

namespace ThreeCubesResearch.UAOrders

def avoids (q : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 6*v ≤ q → v%3 = 2 → ¬ v.Coprime q

private theorem witness (k v a b : ℕ) (hv : 0 < v) (hsize : v ≤ k)
    (hmod : v%6 = 5) (hb : b ∣ 72) (heq : 6*k = b+a*v) :
    ¬ avoids (6*k) := by
  intro avoid
  have h6 : v.Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm v 6, Nat.gcd_rec 6 v, hmod]
    decide
  have h72 : v.Coprime 72 := (h6.pow_right 3).of_dvd_right (by decide)
  have hc : v.Coprime (6*k) := by
    rw [heq, Nat.coprime_add_mul_right_right]
    exact h72.of_dvd_right hb
  exact avoid v hv (by omega) (by omega) hc

theorem class_one {q : ℕ} (hq : 0 < q) (h3 : 3 ∣ q) (avoid : avoids q) :
    q = 3 ∨ q = 6 ∨ q = 9 ∨ q = 12 ∨ q = 18 ∨ q = 24 ∨ q = 30 ∨ q = 60 := by
  by_contra! excl
  by_cases even : 2 ∣ q
  · obtain ⟨k, rfl⟩ : 6 ∣ q := by omega
    by_cases r0 : k % 3 = 0
    · by_cases ev : 2 ∣ k
      · exact witness k (k-1) 6 6 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
      · exact witness k (k-4) 6 24 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
    by_cases r1 : k % 3 = 1
    · by_cases ev : 2 ∣ k
      · by_cases e4 : 4 ∣ k
        · exact witness k (k/2-3) 12 36 (by omega) (by omega) (by omega)
            (by decide) (by omega) avoid
        · exact witness k (k/2-6) 12 72 (by omega) (by omega) (by omega)
            (by decide) (by omega) avoid
      · exact witness k (k-2) 6 12 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
    by_cases ev : 2 ∣ k
    · exact witness k (k-3) 6 18 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
    · exact witness k (k-6) 6 36 (by omega) (by omega) (by omega) (by decide) (by omega) avoid
  · have hc : (2 : ℕ).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 2 q, show q % 2 = 1 by omega]
      decide
    exact avoid 2 (by decide) (by omega) (by decide) hc

theorem largest_index {q : ℕ} (hq : 1 < q)
    (h : ∀ a : ℕ, a < q → a.Coprime q → a % 3 = (q-1)%3 → 6*a < 5*q) :
    q ≤ 5 := by
  have hc : (q-1).Coprime q := by
    rw [show q = (q-1)+1 from by omega]
    simp
  have key := h (q-1) (by omega) hc rfl
  omega

#print axioms class_one
#print axioms largest_index
end ThreeCubesResearch.UAOrders
