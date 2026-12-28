import Dec28OrientAlign

/-! Alignment selects one of the two simple roots of the quadratic with a fixed coefficient sum. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {m u v x z a b : ℤ} {A C D : Eis}

theorem one_branch (p : ℕ) (hp : p.Prime) (cp : IsCoprime (p:ℤ) (a+b))
    (dq : (p:ℤ)∣a^2-a*b+b^2) (ds : (p:ℤ)∣a+b-(x+z))
    (dd : (p:ℤ)∣a*z-b*x) : ¬(p:ℤ)∣x-b := by
  intro e
  have dv : (p:ℤ)∣(a+b)*(a-x) := by
    rw [show (a+b)*(a-x)=a*(a+b-(x+z))+(a*z-b*x) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ds _) dd
  have d : (p:ℤ)∣a-b := by simpa using dvd_add (cp.dvd_of_dvd_mul_left dv) e
  have q : (p:ℤ)∣(a+b)^2 := by
    rw [show (a+b)^2=4*(a^2-a*b+b^2)-3*(a-b)^2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_right dq _) (dvd_mul_of_dvd_right (dvd_pow d (by decide)) _)
  have pp := Nat.prime_iff_prime_int.mp hp
  exact pp.not_isUnit (cp.isUnit_of_dvd' (dvd_refl _) (pp.dvd_of_dvd_pow q))

theorem Aligned.separate (g : Aligned m D C) (hn : m∣D.norm)
    (cp : IsCoprime m (ell D)) (eq : ell C ≡ ell D [ZMOD m]) :
    IsCoprime m (C.re-D.im) := by
  apply CRSplit.coprime_of_prime
  intro p hp dv
  have dn := dv.trans hn
  have hh := (g p hp dv dn).2
  have dd : (p:ℤ)∣D.re*C.im-D.im*C.re := by
    rw [show D.re*C.im-D.im*C.re=(C*star D).im by
      simp only [im_mul,re_star,im_star];ring]
    exact Int.modEq_zero_iff_dvd.mp hh
  rw [norm_formula] at dn
  exact one_branch p hp (cp.of_isCoprime_of_dvd_left dv) dn (dvd_trans dv eq.dvd) dd

#print axioms Aligned.separate

end ThreeCubesResearch.ResidualTransfer
