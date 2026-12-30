import Mathlib

/-! Elimination of one factor before the change of leading field. -/
namespace ThreeCubesResearch.IX.Relay

open Polynomial

/-- Eliminate g before passing from the scaled field to the finer
leading reductions. The common power of X can be removed since the
scaled f still has a nonzero value at zero. -/
theorem strip {K : Type*} [Field K] {a b f g h t u : K[X]} {c : K}
    {m n : ℕ}
    (hd : a*g - b*f = C c * X^(m+n))
    (hq : f*h - g*t = X^m * u) (hf : IsCoprime f X) :
    f ∣ a*u + C c * X^n*t := by
  apply (hf.pow_right (n := m)).dvd_of_dvd_mul_left
  refine ⟨a*h-b*t, ?_⟩
  rw [pow_add] at hd
  linear_combination -a*hq - t*hd

/-- If the unscaled leading f has an X-factor of order k,
the corresponding comparison gives a degree bound on a. -/
theorem carry {K : Type*} [Field K] {a f t u : K[X]} {c : K}
    {k n d : ℕ} (ha : a ≠ 0) (hd : a.natDegree ≤ d) (hn : d < n)
    (hf : X^k ∣ f) (hu : IsCoprime X u)
    (hc : f ∣ a*u + C c * X^n*t) :
    k ≤ d ∧ X^k ∣ a := by
  have h₁ : X^(min k n) ∣ a*u + C c * X^n*t :=
    dvd_trans (pow_dvd_pow _ (min_le_left k n)) (dvd_trans hf hc)
  have h₂ : X^(min k n) ∣ C c * X^n*t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_right k n)) _) _
  have h₃ : X^(min k n) ∣ a := by
    apply hu.pow_left.dvd_of_dvd_mul_right
    simpa using dvd_sub h₁ h₂
  have h₄ := natDegree_le_of_dvd h₃ ha
  rw [natDegree_X_pow] at h₄
  have hk : k ≤ d := by omega
  exact ⟨hk, by simpa [min_eq_left (show k ≤ n by omega)] using h₃⟩

#print axioms strip
#print axioms carry

end ThreeCubesResearch.IX.Relay
