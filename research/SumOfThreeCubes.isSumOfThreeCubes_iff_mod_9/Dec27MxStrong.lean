import Dec27MxCorrect

/-! Strong approximation on the product equation, including points at
which both initial factors share primes with the modulus. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {m a Q₀ R Z : ℤ}

theorem strong (hm : m ≠ 0) (ha : 3*a^2∣m) (na : a≠0)
    (e : Q₀*R ≡ Z^3+a [ZMOD m^3]) :
    ∃ q r z : ℤ, q*r=z^3+a ∧ q≡Q₀ [ZMOD m^3] ∧ r≡R [ZMOD m] ∧ z≡Z [ZMOD m] ∧
      Clean m (a^2-q^3) z := by
  have dm := dvd_pow_self m (by decide : 3≠0)
  obtain ⟨c,p,hc,hp,cp,hb,eq⟩ := replace (pow_ne_zero 3 hm)
    ((dvd_mul_right 3 _).trans (ha.trans dm)) Q₀ a
  have ap := hp.coprime na hb
  have neq : a^2-(c*p)^3 ≠ 0 := by
    intro h
    apply hp.nonunit
    apply (ap.pow_right (n:=2)).isUnit_of_dvd
    rw [sub_eq_zero.mp h]
    exact dvd_pow (dvd_mul_left _ _) (by decide)
  obtain ⟨t,et,ht⟩ := correct ha hc (dvd_mul_right c p) ((eq.mul_right R).trans e)
  obtain ⟨y,hy⟩ := hp.cube (-a)
  have c1 := (coprime_factor cp hc).mul_left (coprime_factor cp dm)
  obtain ⟨u,eu,ey⟩ := crt c1 t y
  obtain ⟨z,ez,cl⟩ := avoid neq u (c*m*p)
  have ep := (((ez.of_dvd (dvd_mul_left _ _)).trans ey).pow 3).trans hy
  have ec := (ez.of_dvd (dvd_mul_right _ _)).trans eu
  have cd : c*m∣z^3+a-c*p*R :=
    (ht.trans ((ec.pow 3).add_right a).symm).dvd
  have pd : p∣z^3+a-c*p*R := by
    obtain ⟨l,hl⟩ := ep.dvd
    exact ⟨-l-c*R,by linear_combination -hl⟩
  obtain ⟨i,hi⟩ := c1.mul_dvd cd pd
  refine ⟨c*p,R+m*i,z,by linear_combination -hi,eq,
    Int.modEq_iff_dvd.mpr ⟨-i,by ring⟩,(ec.of_dvd (dvd_mul_left _ _)).trans et,?_⟩
  intro d hd hl dz
  have cu := root_unit ap.neg_right ep
  exact cl d (((coprime_factor hd.pow_left hc).mul_left hd).mul_left
    (coprime_factor cu.symm dz).symm) hl dz

#print axioms strong
end ThreeCubesResearch.GUCone.Approx.Fixed
