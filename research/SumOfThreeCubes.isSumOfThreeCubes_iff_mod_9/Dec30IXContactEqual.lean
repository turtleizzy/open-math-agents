import Mathlib

/-! Equal multiplicities on a strict degree drop. -/
namespace ThreeCubesResearch.IX.Contact

/-- In the equal-multiplicity case the two quarter-integer slopes
differ by 1/2 and the two missing degree counts vanish. -/
theorem rigid {d k u g : ℤ}
    (_hk : d < 2*k) (hu : d ≤ 2*u)
    (hk' : k ≤ g) (hu' : u ≤ g)
    (h : (4*k-2*d-1)*(4*g-2*d+1) =
         (4*u-2*d+1)*(4*g-2*d-1)) :
    k=g ∧ u=g := by
  have e : (g-k)+(g-u) = 2*(2*g-d)*(k-u) := by linarith
  rcases lt_or_ge u k with h'|h'
  · nlinarith [mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ k-u by omega) (show (0:ℤ) ≤ 2*g-d by omega)]
  · have h₀ := mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℤ) ≤ 2*(2*g-d) by omega) (show k-u ≤ 0 by omega)
    omega

/-- The individual-root bound suffices for the weak threshold.
Use the three multiplicities together to exclude equality at n≥4.
Here n=2g−d and 16*n*μ=4*n^2−1. -/
theorem scalar {d g n μ : ℝ}
    (hn : n = 2*g-d) (hn' : 1 ≤ n)
    (hμ : 16*n*μ = 4*n^2-1)
    (h₁ : 2*μ ≤ 7*g/2-2*d)
    (h₂ : 6*μ*g ≤ (6*g-2*d+3)*(7*g/2-2*d)) :
    3*d-1 < 5*g ∧ (5*g = 3*d → n < 4) := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n by linarith)]
  · intro h
    by_contra! h'
    have hg : g=3*n := by linarith
    have hd : d=5*n := by linarith
    rw [hg,hd] at h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ n+1 by linarith)]

theorem threshold {d g n a u e : ℤ}
    (hn : n=2*g-d) (hd : 3*g=a+d-1) (ha : 2*u ≥ a)
    (he : 3*u+1 ≤ e+a) (hf : e < g)
    (h : 3*d-1 < 5*g ∧ (5*g = 3*d → n < 4)) :
    3*d < 5*g := by omega

#print axioms rigid
#print axioms scalar
#print axioms threshold

end ThreeCubesResearch.IX.Contact
