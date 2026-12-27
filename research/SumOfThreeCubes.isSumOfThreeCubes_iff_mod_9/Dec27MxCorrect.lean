import Dec27MxBound

/-! Choose an arbitrarily large signed inert prime after first taking the
gcd with the modulus. This works even for the zero input residue. -/
namespace ThreeCubesResearch.GUCone.Approx
namespace Fixed

variable {m q a c p : ℤ}

theorem replace (hm : m≠0) (h3 : 3∣m) (q B : ℤ) :
    ∃ c p : ℤ, c∣m ∧ Inert p ∧ IsCoprime m p ∧ |B| < |p| ∧ c*p≡q [ZMOD m] := by
  obtain ⟨v,u,hc,ev,eu⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left q hm)
  let c : ℤ := Int.gcd m q
  have em : m=c*v := ev.trans (mul_comm _ _)
  have eq : q=c*u := eu.trans (mul_comm _ _)
  have cu := Int.isCoprime_iff_gcd_eq_one.mpr hc
  obtain ⟨w,hw,cl⟩ := avoid hm u v
  have cv := coprime_mod hw cu
  have cw : IsCoprime m w := by
    apply isCoprime_of_dvd _ _ (fun h => hm h.1)
    intro d hd _ dm dw
    exact hd (cl d (cv.of_isCoprime_of_dvd_right dw) dm dw)
  obtain ⟨p,hp,hb,ep⟩ := signed_prime hm h3 cw B
  have e : p ≡ u [ZMOD v] := (ep.of_dvd ⟨c,ev⟩).trans hw
  refine ⟨c,p,⟨v,em⟩,hp,coprime_mod ep cw,hb,?_⟩
  rw [em,eq]
  exact e.mul_left'


theorem correct {Z R : ℤ} (ha : 3*a^2∣m) (hc : c∣m^3)
    (hq : c∣q) (e : q*R ≡ Z^3+a [ZMOD m^3]) :
    ∃ t : ℤ, t ≡ Z [ZMOD m] ∧ q*R ≡ t^3+a [ZMOD c*m] := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := e.symm.dvd
  obtain ⟨j,hj⟩ := show c∣m^3 from hc
  obtain ⟨l,hl⟩ : c∣Z^3+a := (e.of_dvd hc).dvd_iff.mp (dvd_mul_of_dvd_left hq R)
  let s := u*Z^4*v
  refine ⟨Z+m^2*s,Int.modEq_iff_dvd.mpr ⟨-m*s,by ring⟩,Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨3*m*u*v*(Z^3-a)*l + j*(3*Z*s^2+m^2*s^3),?_⟩
  dsimp [s]
  linear_combination -hv - m^2*v*hu + 3*m^2*u*v*(Z^3-a)*hl +
    m*(3*Z*(u*Z^4*v)^2+m^2*(u*Z^4*v)^3)*hj

#print axioms correct
end Fixed
end ThreeCubesResearch.GUCone.Approx
