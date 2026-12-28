import Dec28MarkedSupport

/-! Three independent conditions on the inner parameter along one integral progression. -/
namespace ThreeCubesResearch.CubicBalance

open ResidualTransfer

theorem inner_crt {d m A L : ℤ} (dp : 0<d) (mp : 0<m) (lp : 0<L)
    (hd : IsCoprime d A) (dl : IsCoprime d L) (hm : IsCoprime m d)
    (ma : IsCoprime m A) (ml : IsCoprime m L) (z w β : ℤ) :
    ∃ a b : ℤ, 0<a ∧ ∀ i : ℕ, let t := a*i+b
      β ≡ t [ZMOD L] ∧ z ≡ A*t [ZMOD d] ∧ w ≡ A*t [ZMOD m] := by
  obtain ⟨u,v,h⟩ := hd
  obtain ⟨q,r,g⟩ := ma
  obtain ⟨t,eb,ez⟩ := NormLift.crt dl.symm β (z*v)
  obtain ⟨b,et,ew⟩ := NormLift.crt (ml.mul_right hm).symm t (w*r)
  refine ⟨(L*d)*m,b,by positivity,?_⟩
  intro i
  have e : b ≡ L*d*m*i+b [ZMOD L*d*m] := Int.modEq_iff_dvd.mpr ⟨i,by ring⟩
  have f := et.trans (e.of_dvd (dvd_mul_right ..))
  refine ⟨eb.trans (f.of_dvd (dvd_mul_right ..)),?_,?_⟩
  · apply Int.ModEq.trans _ ((ez.trans (f.of_dvd (dvd_mul_left ..))).mul_left A)
    exact Int.modEq_iff_dvd.mpr ⟨-u*z,by linear_combination z*h⟩
  apply Int.ModEq.trans _ ((ew.trans (e.of_dvd (dvd_mul_left ..))).mul_left A)
  exact Int.modEq_iff_dvd.mpr ⟨-q*w,by linear_combination w*g⟩

#print axioms inner_crt

end ThreeCubesResearch.CubicBalance
