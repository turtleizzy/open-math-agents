import Dec27CRSplitSeed

/-! A quadratic progression of integral specializations of a rational seed. -/

namespace ThreeCubesResearch.CRSplit

structure Chart (m H K B C D t z : ℤ) : Prop where
  s : Seed m H K B
  ce : C=m^2*K^4+24*K*H^3
  de : D=4*(B*H)
  t4 : 4 ∣ t
  cp : IsCoprime (B*H) t
  e : D*z=C+3*t^2

variable {m H K B C D t z : ℤ}

theorem Seed.make_chart (s : Seed m H K B) : ∃ C D t z, Chart m H K B C D t z := by
  have sp := s.bs.mul s.hs
  have ch := (cop_residual s.cop s.e).symm
  have cp4 : IsCoprime (B*H) 4 := by simpa using sp.two.pow_right (n:=2)
  obtain ⟨j,hj⟩ := sp.sqrt
  obtain ⟨q,hq⟩ := hj.symm.dvd
  have cj : IsCoprime (B*H) j := by
    obtain ⟨v,w,e⟩ := sp.three
    exact ⟨v+w*q,-w*j,by linear_combination e-w*hq⟩
  let a := j*m*K^2
  have ca : IsCoprime (B*H) a := by
    have c := s.copB.mul_left s.cop
    exact (cj.mul_right c.of_mul_right_left).mul_right c.of_mul_right_right.pow_right
  obtain ⟨u,v,hv⟩ := s.hs.three
  obtain ⟨b,hb,hh⟩ := NormLift.crt ch a (v*a)
  obtain ⟨t,ht,h4⟩ := NormLift.crt cp4 b 0
  have t4 : 4 ∣ t := by simpa using h4.dvd
  obtain ⟨r,hr⟩ := (hb.trans (ht.of_dvd (dvd_mul_right _ _))).dvd
  obtain ⟨w,hw⟩ := (hh.trans (ht.of_dvd (dvd_mul_left _ _))).dvd
  have he : 3*t-a=H*(3*w-u*a) := by linear_combination 3*hw+a*hv
  have ct : IsCoprime (B*H) t := by
    apply IsCoprime.mul_left
    · obtain ⟨x,y,e⟩ := ca.of_mul_left_left
      exact ⟨x-r*y,y,by linear_combination e+y*hr⟩
    · obtain ⟨x,y,e⟩ := ca.of_mul_left_right
      exact ⟨x-(3*w-u*a)*y,3*y,by linear_combination e+y*he⟩
  let C := m^2*K^4+24*K*H^3
  have ha : a^2+3*m^2*K^4=B*H*q*m^2*K^4 := by
    unfold a
    linear_combination m^2*K^4*hq
  have db : B ∣ C+3*t^2 := by
    refine ⟨-8*K+3*(t+a)*r+3*H*q*m^2*K^4,?_⟩
    unfold C
    linear_combination 8*K*s.e+3*(t+a)*hr+3*ha
  have dh : H ∣ C+3*t^2 := by
    apply s.hs.three.dvd_of_dvd_mul_left
    refine ⟨72*K*H^2+(3*t+a)*(3*w-u*a)+B*q*m^2*K^4,?_⟩
    unfold C
    linear_combination (3*t+a)*he+ha
  have d4 : 4 ∣ C+3*t^2 := by
    obtain ⟨x,hx⟩ := s.pair
    obtain ⟨y,hy⟩ := t4
    refine ⟨x^2*K^2+6*K*H^3+12*y^2,?_⟩
    unfold C
    linear_combination K^2*(m*K+2*x)*hx+3*(t+4*y)*hy
  obtain ⟨z,hz⟩ := cp4.symm.mul_dvd d4 (ch.mul_dvd db dh)
  exact ⟨C,4*(B*H),t,z,s,rfl,rfl,t4,ct,hz.symm⟩

def val {R : Type*} [CommRing R] (D t z r : R) : R := z+6*t*r+3*D*r^2

theorem Chart.move (c : Chart m H K B C D t z) (r : ℤ) :
    Chart m H K B C D (t+D*r) (val D t z r) := by
  refine ⟨c.s,c.ce,c.de,?_,?_,?_⟩
  · exact dvd_add c.t4 (dvd_mul_of_dvd_left (by rw [c.de];exact dvd_mul_right _ _) _)
  · obtain ⟨x,y,e⟩ := c.cp
    exact ⟨x-4*y*r,y,by linear_combination e+y*r*c.de⟩
  · unfold val
    linear_combination c.e

theorem Chart.positive (c : Chart m H K B C D t z) : 0<D := by
  rw [c.de]
  exact mul_pos (by decide) (mul_pos c.s.bpos c.s.hpos)

theorem Chart.pair (c : Chart m H K B C D t z) : 2 ∣ m*z := by
  obtain ⟨x,hx⟩ := c.s.pair
  obtain ⟨w,hw⟩ := c.t4
  have he : (2:ℤ) ∣ B*H*(m*z) := by
    refine ⟨x^3*K+3*m*K*H^3+6*m*w^2,?_⟩
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination m*c.e-m*z*c.de+m*c.ce+
      K*((m*K)^2+2*x*m*K+4*x^2)*hx+3*m*(t+4*w)*hw
  exact (c.s.bs.mul c.s.hs).two.symm.dvd_of_dvd_mul_left he

#print axioms Seed.make_chart
#print axioms Chart.move
#print axioms Chart.pair

end ThreeCubesResearch.CRSplit
