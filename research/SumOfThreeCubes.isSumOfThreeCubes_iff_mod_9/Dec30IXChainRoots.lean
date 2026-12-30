import Mathlib

/-! The two evaluated factors of a resultant and the determinant transfer. -/
namespace ThreeCubesResearch.IX.Chain

open Polynomial

/-- Two distinct roots in an integral affine chart contribute a product
of divisors in the resultant. We specify the factorization explicitly
so no assumption about existence of roots is built into the ring. -/
theorem two_roots {R : Type*} [CommRing R] [IsDomain R]
    {u v x y : R} {F G Q : R[X]} {n : ℕ}
    (hq : Q = (X-C x) * (X-C y) * G) (hg : G ≠ 0)
    (hn : F.natDegree ≤ n)
    (hx : u ∣ eval x F) (hy : v ∣ eval y F) :
    u*v ∣ Q.resultant F Q.natDegree n := by
  have h₁ := X_sub_C_ne_zero x
  have h₂ := X_sub_C_ne_zero y
  rw [hq, natDegree_mul (mul_ne_zero h₁ h₂) hg,
    resultant_mul_left _ _ _ _ hn,
    natDegree_mul h₁ h₂, resultant_mul_left _ _ _ _ hn,
    natDegree_X_sub_C, natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ _ hn, resultant_X_sub_C_left _ _ _ hn]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hx hy) _

/-- A common factor transfers along a determinant identity whenever
the middle pair is not zero modulo that factor. -/
theorem transfer {K : Type*} [Field K]
    {u v w x y z Q : K[X]}
    (h : IsCoprime u v) (ha : Q ∣ u*x-v*w) (hb : Q ∣ u*z-v*y) :
    Q ∣ w*z-x*y := by
  obtain ⟨a,b,hab⟩ := h
  have hu : Q ∣ u*(w*z-x*y) := by
    convert dvd_sub (dvd_mul_of_dvd_right hb w)
      (dvd_mul_of_dvd_right ha y) using 1
    ring
  have hv : Q ∣ v*(w*z-x*y) := by
    convert dvd_sub (dvd_mul_of_dvd_right hb x)
      (dvd_mul_of_dvd_right ha z) using 1
    ring
  convert dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_right hv b) using 1
  linear_combination -(w*z-x*y)*hab

#print axioms two_roots
#print axioms transfer

end ThreeCubesResearch.IX.Chain
