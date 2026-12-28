import Dec28SingleFactor

/-! A residue of the error for every transferred pair, including the original square-denominator path. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r t m Y d : ℤ} {U : Vec ℤ} {V T : Eis}

theorem Row.unit_mark (w : Row n C D (A n C D*t) Y d T V U)
    (a : A n C D ≠ 0) : Rel t 1 V := by
  have ae : (A n C D:Eis)≠0 := by exact_mod_cast a
  have ev : V=single n C D t U :=
    mul_left_cancel₀ (pow_ne_zero 2 ae) (w.pair.symm.trans (psi_single a t U))
  rw [ev]
  exact single_mark _ _ _ _ dvd_rfl

theorem Row.divisor_mark (w : Row n C D (A n C D*t) Y d T V U)
    (a : A n C D ≠ 0) : W n C D ≡ D^3*T.norm*d [ZMOD t^2] := by
  obtain ⟨h,e⟩ := (change_square n C D (A n C D*t)).dvd
  rw [w.factor] at e
  refine Int.modEq_iff_dvd.mpr ⟨h,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 a)
  linear_combination e

theorem Row.residue (w : Row n C D (A n C D*t) Y d T V U)
    (a : A n C D ≠ 0) :
    W n C D - D^3*f T ≡ D^3*T.norm*(d-((T*V).re+(T*V).im)) [ZMOD t] := by
  have e : f T ≡ ((T*V).re+(T*V).im)*T.norm [ZMOD t] := by
    rw [f_eq]
    have h : Rel t T (T*V) := by simpa using (Rel.refl T).mul (w.unit_mark a)
    exact (h.1.add h.2).mul_right _
  apply (((w.divisor_mark a).of_dvd (dvd_pow_self _ (by decide : 2≠0))).sub
    (e.mul_left (D^3))).trans
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

theorem Row.necessary (w : Row n C D r Y d T V U) (a : A n C D ≠ 0)
    (q : A n C D*m∣r) (e : d=(T*V).re+(T*V).im) :
    m ∣ W n C D - D^3*f T := by
  obtain ⟨t,rfl⟩ := q
  rw [mul_assoc] at w
  have z := w.residue a
  rw [←e,sub_self,mul_zero] at z
  exact dvd_trans (dvd_mul_right _ _) (z.dvd_iff.mpr (dvd_zero _))

#print axioms Row.necessary
#print axioms Row.residue

end ThreeCubesResearch.CubicBalance
