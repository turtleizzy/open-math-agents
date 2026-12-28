import Dec28FractionDivide
import Dec28MarkedDraw

/-! Four congruences with an explicit integral period for the moving ratio. -/
namespace ThreeCubesResearch.CubicBalance

open ResidualTransfer

theorem fraction_crt {d m A L B : ℤ}
    (hd : IsCoprime d A) (dl : IsCoprime d L) (db : IsCoprime d B)
    (hm : IsCoprime m d) (ma : IsCoprime m A) (ml : IsCoprime m L)
    (mb : IsCoprime m B) (bl : IsCoprime B L) (z w β i : ℤ) :
    ∃ b : ℤ, ∀ t : ℤ, b ≡ t [ZMOD L*B*d*m] →
      β ≡ t [ZMOD L] ∧ i ≡ t [ZMOD B] ∧ z ≡ A*t [ZMOD d] ∧ w ≡ A*t [ZMOD m] := by
  obtain ⟨u,v,h⟩ := hd
  obtain ⟨q,r,g⟩ := ma
  obtain ⟨s,eβ,ei⟩ := NormLift.crt bl.symm β i
  obtain ⟨a,es,ez⟩ := NormLift.crt (dl.mul_right db).symm s (z*v)
  obtain ⟨b,ea,ew⟩ := NormLift.crt ((ml.mul_right mb).mul_right hm).symm a (w*r)
  refine ⟨b,?_⟩
  intro t e
  have f := ea.trans (e.of_dvd (dvd_mul_right ..))
  have j := es.trans (f.of_dvd (dvd_mul_right ..))
  refine ⟨eβ.trans (j.of_dvd (dvd_mul_right ..)),ei.trans (j.of_dvd (dvd_mul_left ..)),?_,?_⟩
  · apply Int.ModEq.trans _ ((ez.trans (f.of_dvd (dvd_mul_left ..))).mul_left A)
    exact Int.modEq_iff_dvd.mpr ⟨-u*z,by linear_combination z*h⟩
  apply Int.ModEq.trans _ ((ew.trans (e.of_dvd (dvd_mul_left ..))).mul_left A)
  exact Int.modEq_iff_dvd.mpr ⟨-q*w,by linear_combination w*g⟩

#print axioms fraction_crt

end ThreeCubesResearch.CubicBalance
