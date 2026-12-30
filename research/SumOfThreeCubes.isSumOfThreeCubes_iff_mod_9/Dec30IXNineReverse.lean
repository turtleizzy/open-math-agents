import Mathlib

/-! Incompatibility of the two leading endpoint identities. -/
namespace ThreeCubesResearch.IX.Nine

open Polynomial

/-- Work in the affine chart in which the variable is the second
horizontal coordinate of the note. The preceding residual A has
nonzero constant term and the new denominator D misses its top term.
Then the incoming order cannot be exactly m if the outgoing reverse
comparison produced the indicated monomial. -/
theorem no_reverse_monomial {K : Type*} [Field K]
    {A H D F U V : K[X]} {m : ℕ}
    (ha : A.coeff 0 ≠ 0) (hd : D.natDegree < m)
    (hf : F = X*U*D + X^(m+1)*V)
    (low : X^m ∣ A*D-H*F)
    (high : ¬ X^(m+1) ∣ A*D-H*F) : False := by
  have hp : ¬ X ∣ A-X*U*H := by
    rw [X_dvd_iff, coeff_sub]
    simp [ha]
  have hv : X^m ∣ (A-X*U*H)*D := by
    have he : (A-X*U*H)*D = (A*D-H*F) + X^m*(X*H*V) := by
      rw [hf,pow_succ]
      ring
    rw [he]
    exact dvd_add low (dvd_mul_right _ _)
  have hc : IsCoprime (X^m) (A-X*U*H) :=
    (irreducible_X.coprime_iff_not_dvd.mpr hp).pow_left
  have hD : D = 0 := by
    by_contra hne
    have h := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hv) hne
    rw [natDegree_X_pow] at h
    omega
  apply high
  rw [hf,hD]
  exact ⟨-H*V,by ring⟩

#print axioms no_reverse_monomial

end ThreeCubesResearch.IX.Nine
