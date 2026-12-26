import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic behind the common denominator on squarefree pair-sum planes.
The closure hypothesis in the final statements is geometric and proved on paper. -/

namespace ThreeCubesResearch.Dec26DTRPairSum

theorem model {x d z n : ℚ} (h : x^3+(d-x)^3+z^3=n) :
    let X := -3*d*z
    let Y := 9*d^2*x
    Y^2-9*d^3*Y=X^3+27*d^3*(n-d^3) := by
  dsimp only
  linear_combination 27*d^3*h

theorem model_three {x k z n : ℚ} (h : x^3+(3*k-x)^3+z^3=n) :
    let X := -k*z
    let Y := 3*k^2*x
    Y^2-9*k^3*Y=X^3+k^3*(n-27*k^3) := by
  dsimp only
  linear_combination k^3*h

theorem model_nine {x k z n : ℚ} (h : x^3+(9*k-x)^3+z^3=n) :
    let X := -3*k*z
    let Y := 27*k^2*x
    Y^2-243*k^3*Y=X^3+27*k^3*(n-729*k^3) := by
  dsimp only
  linear_combination 27*k^3*h

/-- With d = 9k and x = u/3, an integral z would force the residue below.
For n in the three cube classes it forces u to vanish modulo three. -/
theorem nine_residue :
    ∀ k u z : ZMod 9, 3*k≠0 →
      (z^3+3*k*u^2=0 ∨ z^3+3*k*u^2=1 ∨ z^3+3*k*u^2= -1) →
      3*u=0 := by decide +kernel

def Closed (D : ℤ → ℕ) : Prop :=
  ∀ (c : ℕ) (m n a b : ℤ), c ∣ D m → c ∣ D n → c ∣ D (m*a + n*b)

theorem multiple {D : ℤ → ℕ} (h : Closed D) {m n : ℤ} (hd : m ∣ n) :
    D m ∣ D n := by
  obtain ⟨k,rfl⟩ := hd
  simpa only [mul_zero, add_zero] using h (D m) m m k 0 (dvd_refl _) (dvd_refl _)

theorem strong_divisibility {D : ℤ → ℕ} (h : Closed D) (m n : ℤ) :
    D (Int.gcd m n) = Nat.gcd (D m) (D n) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (multiple h (Int.gcd_dvd_left _ _)) (multiple h (Int.gcd_dvd_right _ _))
  · rw [Int.gcd_eq_gcd_ab]
    exact h _ _ _ _ _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- The point witnessing integrality at p may depend on p. -/
theorem separate_primes {D : ℤ → ℕ} (h : Closed D)
    (witness : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ p ∣ D m) : D 1 = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨m,hm⟩ := witness p hp
  exact hm (hd.trans (multiple h (one_dvd _)))

/-- Boundary normalization for the original Pell variables c = 9*d and b. -/
theorem pell_boundary {a c b d : ℚ} (hc : c=9*d)
    (h : b^3+54*d^3+2*d*(a*c)^2=0) :
    27*b^3 = -2*(1+3*a^2)*c^3 := by
  subst c
  linear_combination 27*h

#print axioms model
#print axioms model_three
#print axioms model_nine
#print axioms nine_residue
#print axioms multiple
#print axioms strong_divisibility
#print axioms separate_primes
#print axioms pell_boundary

end ThreeCubesResearch.Dec26DTRPairSum
