import Dec28OrientPartition

/-! Arbitrary units for the coefficient sum and the two coordinates on disjoint sets of primes. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {m M P : ℕ} {H a b c d r s t f : ℤ}

theorem scalar_ready (g : Good f P m) (p : Partition m a b c) (hd : (m:ℤ)∣H)
    (cr : IsCoprime (m:ℤ) r) (cs : IsCoprime (m:ℤ) s) (ct : IsCoprime (m:ℤ) t) :
    ∃ x z : ℤ, IsCoprime (m:ℤ) (x+z) ∧ x^2-x*z+z^2 ≡ H [ZMOD m] ∧
      x+z ≡ r [ZMOD a] ∧ x ≡ s [ZMOD b] ∧ z ≡ t [ZMOD c] := by
  obtain ⟨A,na,pa⟩ := g.primitive
  have cn : IsCoprime (m:ℤ) 3 := by
    apply CRSplit.coprime_of_prime
    intro q hq u v
    have eq : q=3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (by exact_mod_cast v)
    have h := (g.prime q hq u).2.1
    omega
  have hu := (pa.invertible (dvd_of_eq na.symm) cn).1
  have hv : IsCoprime (m:ℤ) (3*A.re*A.im) := by
    apply cop_mod (hu.mul_right hu)
    rw [Int.modEq_iff_dvd,show 3*A.re*A.im-ell A*ell A= -A.norm by
      rw [norm_formula];unfold ell;ring,na]
    exact dvd_neg.mpr (dvd_refl _)
  obtain ⟨u,cp,eu,ev,ew⟩ := p.three hu hv.of_mul_right_left.of_mul_right_right
    hv.of_mul_right_right cr cs ct
  refine ⟨A.re*u,A.im*u,?_,?_,?_,ev,ew⟩
  · rw [←add_mul];exact hu.mul_right cp
  · have dv : (m:ℤ)∣(A.re*u)^2-A.re*u*(A.im*u)+(A.im*u)^2 := by
      rw [show (A.re*u)^2-A.re*u*(A.im*u)+(A.im*u)^2=A.norm*u^2 by rw [norm_formula];ring,na]
      exact dvd_mul_right ..
    exact Int.modEq_iff_dvd.mpr (dvd_sub hd dv)
  · rw [←add_mul];exact eu

#print axioms scalar_ready

end ThreeCubesResearch.ResidualTransfer
