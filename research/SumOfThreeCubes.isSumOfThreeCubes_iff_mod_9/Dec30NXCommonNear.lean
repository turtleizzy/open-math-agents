import Dec30NXCommonNearQuad

/-! Rotations can be kept arbitrarily close to one when all coefficients match the base. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {p x h : ℤ} {B : Eis}

theorem near_unit (i : EqE (p^3) 1 B) : IsCoprime B.norm p :=
  cop_transfer ((i.norm.of_dvd (dvd_pow_self _ (by decide)))) (by simpa using (isCoprime_one_left : IsCoprime (1:ℤ) p))

theorem near_aim (q : Prime p) (w : ¬p^4∣1-2*x) (e : EqE (p^12) (line x) B)
    (j : (1:ℤ) ≡ h [ZMOD p^12]) (k : ℕ) :
    ∃ R : Eis, EqE (p^3) 1 R ∧ Aim (p^k) B h R := by
  have a : 3*(1-2*x) ≡ jj B h [ZMOD p^12] := by
    rw [jj,show 3*(1-2*x) = -4*(line x).re+2*(line x).im+1 by dsimp [line];ring]
    exact ((e.re.mul_left _).add (e.im.mul_left _)).add j
  have v : ¬p^5∣jj B h := fun t => derivative_order q w
    ((a.of_dvd (pow_dvd_pow _ (by decide))).dvd_iff.mpr t)
  have l : p^12∣cc B h := by
    have z := (e.re.add e.im).sub j
    have b : (line x).re+(line x).im-1=0 := by dsimp [line];ring
    rw [b] at z
    exact Int.modEq_zero_iff_dvd.mp z.symm
  obtain ⟨s,i,t⟩ := near_quad q v l (aa B h) k
  exact ⟨⟨1,s⟩,⟨Int.ModEq.refl _,(Int.modEq_zero_iff_dvd.mpr i).symm⟩,
    (angular _ _ _ _ _).mpr (by simpa using t)⟩

#print axioms near_aim

end Common

end ThreeCubesResearch.NX
