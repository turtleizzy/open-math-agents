import Dec27IDGeneralFrame

/-! Necessary arithmetic of an affine shift whose unscaled source has
exact denominator D and whose translation is an integer triple. -/
namespace ThreeCubesResearch.ID.Translate

variable {n G D a b c u v w d : ℤ}

def mixed (D a b c u v w : ℤ) :=
  a*b*c-D*(u*b*c+v*a*c+w*a*b)+3*D^2*(a*v*w+b*u*w+c*u*v)

theorem Jet.product (j : Jet n G D a b c u v w) :
    G*mixed D a b c u v w = D^3*n*(u*v*w) := by
  unfold mixed
  linear_combination u*v*w*j.source - a*b*c*j.base +
    (u*b*c+v*a*c+w*a*b)*j.first - (a*v*w+b*u*w+c*u*v)*j.second

theorem Jet.polar (j : Jet n G D a b c u v w) (hn : n≠0)
    (e : n*(1-d)=27*G) :
    (1-d)*mixed D a b c u v w=27*D^3*(u*v*w) := by
  apply mul_left_cancel₀ hn
  linear_combination mixed D a b c u v w*e + 27*j.product

theorem unit_mod (h : D∣d) : IsCoprime D (1-d) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,1,by linear_combination -hk⟩

theorem Jet.cubic_dvd (j : Jet n G D a b c u v w) (hn : n≠0)
    (e : n*(1-d)=27*G) (h : D∣d) :
    D^3 ∣ mixed D a b c u v w := by
  apply (show IsCoprime (D^3) (1-d) from (unit_mod h).pow_left).dvd_of_dvd_mul_left
  rw [j.polar hn e]
  exact ⟨27*(u*v*w),by ring⟩

theorem Jet.support (j : Jet n G D a b c u v w) (hn : n≠0)
    (e : n*(1-d)=27*G) (h : D∣d) : D ∣ a*b*c := by
  obtain ⟨k,hk⟩ := j.cubic_dvd hn e h
  unfold mixed at hk
  exact ⟨D^2*k+(u*b*c+v*a*c+w*a*b)-3*D*(a*v*w+b*u*w+c*u*v),
    by linear_combination hk⟩

theorem Jet.hesse (j : Jet n G D a b c u v w) (hn : n≠0)
    (e : n*(1-d)=27*G) (h : D∣d) :
    1-d ∣ 27*(u*v*w) := by
  apply (show IsCoprime (1-d) (D^3) from (unit_mod h).symm.pow_right).dvd_of_dvd_mul_left
  exact ⟨mixed D a b c u v w,by linear_combination -j.polar hn e⟩

#print axioms Jet.product
#print axioms Jet.cubic_dvd
#print axioms Jet.support
#print axioms Jet.hesse

end ThreeCubesResearch.ID.Translate
