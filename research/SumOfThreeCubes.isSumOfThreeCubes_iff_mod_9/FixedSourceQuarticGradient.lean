import FixedSourceTangentQuartic

namespace ThreeCubesResearch.FixedSourceTangentQuartic
variable {K : Type*} [CommRing K]

/-- Exact coefficient of the first variation of the quartic in any direction. -/
theorem partials (x y z u v w i j l : K) :
    let c₀ := Polynomial.C (R:=K); let T := Polynomial.X (R:=K);
    (quartic (c₀ x) (c₀ y) (c₀ z) (c₀ u+c₀ i*T) (c₀ v+c₀ j*T) (c₀ w+c₀ l*T)).coeff 1 =
      4*(i*gradient (A x y z u v w) (B x y z u v w) (C u v w) x u+
         j*gradient (A x y z u v w) (B x y z u v w) (C u v w) y v+
         l*gradient (A x y z u v w) (B x y z u v w) (C u v w) z w) := by
  have one (f : Polynomial K) : f.coeff 1=f.derivative.eval 0 := by
    rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]; simp
  dsimp only
  rw [one]
  simp [quartic,A,B,C,gradient,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_ofNat]
  ring

#print axioms partials
end ThreeCubesResearch.FixedSourceTangentQuartic
