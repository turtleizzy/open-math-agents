import Dec27IDSameGcd
import Dec27IDSameChord

/-! A binary cubic family with a prescribed common denominator factor. -/
namespace ThreeCubesResearch.ID.Same

structure Row (a u v b w c n x y z : ℤ) : Prop where
  hw : 2*w=b^2+9*a*b
  hx : x=u*w+18*a*v
  hy : y=u*(b^2-w)-18*a*v
  hc : c=2*u*a^2+3*b*(b*u+4*v)
  hz : z=c-3*u*a^2
  sol : x^3+y^3+z^3=n

variable {a u v b w c n x y z : ℤ}

theorem supply (b u v : ℤ) (ha : Odd a) : ∃ w c n x y z : ℤ, Row a u v b w c n x y z := by
  obtain ⟨l,hl⟩ := ha
  have hw : ∃ w : ℤ, 2*w=b^2+9*a*b := by
    obtain ⟨t,ht⟩ : ∃ t : ℤ, b=2*t ∨ b=2*t+1 := ⟨b/2,by omega⟩
    rcases ht with h|h
    · exact ⟨2*t^2+9*a*t,by rw [h];ring⟩
    exact ⟨2*t^2+11*t+5+9*l*(2*t+1),by rw [h,hl];ring⟩
  obtain ⟨w,hw⟩ := hw
  let c := 2*u*a^2+3*b*(b*u+4*v)
  let x := u*w+18*a*v
  let y := u*(b^2-w)-18*a*v
  let z := c-3*u*a^2
  exact ⟨w,c,x^3+y^3+z^3,x,y,z,hw,rfl,rfl,rfl,rfl,rfl⟩

theorem Row.add (h : Row a u v b w c n x y z) : x+y=u*b^2 := by
  rw [h.hx,h.hy];ring

theorem Row.sub (h : Row a u v b w c n x y z) : x-y=9*a*(b*u+4*v) := by
  rw [h.hx,h.hy]
  linear_combination u*h.hw

theorem Row.rel (h : Row a u v b w c n x y z) : b*(x-y)=3*a*c-6*u*a^3 := by
  rw [h.sub,h.hc];ring

theorem Row.level (h : Row a u v b w c n x y z) : 4*n=u^3*b^6-9*u*a^2*c^2+4*c^3 := by
  have hi : 4*n=(x+y)^3+3*(x+y)*(x-y)^2+4*z^3 := by
    rw [←h.sol];ring
  rw [h.add,h.hz,show 3*(u*b^2)*(x-y)^2=3*u*(b*(x-y))^2 by ring,h.rel] at hi
  linear_combination hi

theorem Row.scale (h : Row a u v b w c n x y z) (hb : b≠0) (hc : c≠0) :
    Scale a u b c (-3*u*a^3-b*x) n x y z := by
  refine ⟨hb,hc,?_,by ring,?_,h.hz.symm,h.level⟩
  · unfold MixedResolventChord.r
    linear_combination b*h.add+h.rel
  linear_combination h.rel

theorem Row.odd (h : Row a u v b w c n x y z) (hn : Squarefree n) : ¬(2:ℤ)∣u := by
  rintro ⟨i,hi⟩
  have hx : x=2*(i*w+9*a*v) := by rw [h.hx,hi];ring
  have hy : y=2*(i*(b^2-w)-9*a*v) := by rw [h.hy,hi];ring
  have hz : z=2*(3*b*(b*i+2*v)-i*a^2) := by rw [h.hz,h.hc,hi];ring
  apply Int.prime_two.not_isUnit
  apply hn
  rw [←h.sol,hx,hy,hz]
  exact ⟨2*((i*w+9*a*v)^3+(i*(b^2-w)-9*a*v)^3+(3*b*(b*i+2*v)-i*a^2)^3),by ring⟩

theorem Row.uc (h : Row a u v b w c n x y z) (hn : Squarefree n) : IsCoprime u c := by
  have hu : u≠0 := by intro he;exact h.odd hn (by rw [he];simp)
  apply isCoprime_of_prime_dvd (fun e => hu e.1)
  intro p hp hm hk
  have h2 : ¬p∣2 := by
    intro e
    have hc := hp.irreducible.dvd_symm Int.prime_two.irreducible e
    exact h.odd hn (dvd_trans hc hm)
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := hk
  have he : p*p∣4*n := by
    rw [h.level,hi,hj]
    exact ⟨p*(i^3*b^6-9*i*a^2*j^2+4*j^3),by ring⟩
  have ha : IsCoprime (p*p) (4:ℤ) := by
    rw [←sq,show (4:ℤ)=2^2 by decide]
    exact (hp.coprime_iff_not_dvd.mpr h2).pow_left.pow_right
  exact hp.not_isUnit (hn p (ha.dvd_of_dvd_mul_left he))

#print axioms supply
#print axioms Row.level
#print axioms Row.scale
#print axioms Row.odd
#print axioms Row.uc

end ThreeCubesResearch.ID.Same
