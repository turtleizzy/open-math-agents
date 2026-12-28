import Dec28OrientBranch

/-! The chosen branch and coefficient sum determine each coordinate to every requested precision. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {m : ℤ} {k : ℕ} {C D : Eis}

theorem Aligned.recover (g : Aligned m D C) (hn : m∣D.norm)
    (cp : IsCoprime m (ell D)) (ct : IsCoprime m 3)
    (eq : ell C ≡ ell D [ZMOD m^(k+1)]) (e : C.norm ≡ D.norm [ZMOD m^(k+1)]) :
    Rel (m^(k+1)) C D := by
  have cs := g.separate hn cp (eq.of_dvd (dvd_pow_self _ (by omega)))
  have u : C.norm-D.norm-(ell C-ell D)*(ell C+ell D-3*C.re)=
      3*(C.re-D.im)*(C.re-D.re) := by
    rw [norm_formula,norm_formula]
    unfold ell
    ring
  have d := dvd_sub e.symm.dvd (dvd_mul_of_dvd_left eq.symm.dvd (ell C+ell D-3*C.re))
  rw [u] at d
  have ex := Int.modEq_iff_dvd.mpr ((ct.mul_right cs).pow_left.dvd_of_dvd_mul_left d)
  refine ⟨ex.symm,?_⟩
  simpa only [ell,add_sub_cancel_left] using eq.sub ex.symm

theorem Good.modulus {b : ℤ} {P M : ℕ} (g : Good b P m) (r : Range b P M) :
    IsCoprime m 3 := by
  apply (g.coprime r).symm.of_isCoprime_of_dvd_right
  exact_mod_cast dvd_trans (by decide : 3∣(27:ℕ)) r.ram

#print axioms Aligned.recover

end ThreeCubesResearch.ResidualTransfer
