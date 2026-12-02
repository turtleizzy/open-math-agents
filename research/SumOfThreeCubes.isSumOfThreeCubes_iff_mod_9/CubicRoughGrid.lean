import SquarefreeCubicMoments

/-! The finite distribution hypotheses used by the dimension-three sieve.
The hit test can be evaluated on an arithmetic progression of parameter pairs. -/
namespace ThreeCubesResearch.SquarefreeCubicDensities
open Finset

structure RoughGrid (a b c d : ℤ) where
  hit : ℕ × ℕ → ℕ → Bool
  weight : ℕ → ℝ
  localBounds : ∀ p : ℕ, p.Prime →
    0 ≤ weight p ∧ weight p < 1 ∧ weight p ≤ 3/(p:ℝ)
  moment : ∀ (X : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
    let q := ∏ p ∈ P, p
    |(∑ z ∈ (Ico X (2*X) ×ˢ Ico X (2*X)),
       ∏ p ∈ P, (if hit z p then (1:ℝ) else 0)) - X^2*(∏ p ∈ P, weight p)| ≤
       rho a b c d q*(2*((X:ℝ)/q)+1)

theorem local_density (a b c d : ℤ) (cop : IsCoprime a d) (p : ℕ) (hp : p.Prime) :
    0≤density a b c d p ∧ density a b c d p<1 ∧ density a b c d p≤3/(p:ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have bp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have bd := local_bound a b c d p cop
  unfold density;rw [rho_pos_mod]
  refine ⟨by positivity,?_,?_⟩
  · apply (div_lt_iff₀ (by positivity)).mpr;simpa using (show ((roots p a b c d).card:ℝ)<(p:ℝ)^2 by exact_mod_cast bd.2)
  · apply (div_le_div_iff₀ (by positivity) bp).mpr
    have z : ((roots p a b c d).card:ℝ)≤3*(p:ℝ) := by exact_mod_cast bd.1
    nlinarith [mul_le_mul_of_nonneg_right z bp.le]

noncomputable def homogeneousGrid (a b c d : ℤ) (cop : IsCoprime a d) : RoughGrid a b c d where
  hit := actualHit a b c d
  weight := density a b c d
  localBounds := local_density a b c d cop
  moment := cubic_moment a b c d

end ThreeCubesResearch.SquarefreeCubicDensities
