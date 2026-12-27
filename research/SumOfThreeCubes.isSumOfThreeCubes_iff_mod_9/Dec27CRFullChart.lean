import Dec27CRWholePrescribe

/-! A quadratic progression of integral specializations of a rational seed. -/

namespace ThreeCubesResearch.CRSplit.Full

open Whole

structure Seed (b H K B : ℤ) : Prop where
  hpos : 0<H
  bpos : 0<B
  e : B=K^3-b*H^3
  hmod : H ≡ 1 [ZMOD 3]
  kmod : K^3-b ≡ 1 [ZMOD 3]
  cop : IsCoprime H K
  copB : IsCoprime B K
  hs : Split H
  bs : Split B

structure Chart (b H K B C D t z : ℤ) : Prop where
  s : Seed b H K B
  ce : C=K^4+8*b*K*H^3
  de : D=4*(B*H)
  t4 : K^2 ≡ t [ZMOD 4]
  cp : IsCoprime (B*H) t
  e : D*z=C+3*t^2

variable {b H K B C D t z : ℤ}

theorem Seed.make_chart (s : Seed b H K B) : ∃ C D t z, Chart b H K B C D t z := by
  have sp := s.bs.mul s.hs
  have ch : IsCoprime B H := by
    obtain ⟨x,y,h⟩ := s.cop.pow_right (n:=3)
    exact ⟨y,x+b*y*H^2,by linear_combination h+y*s.e⟩
  have cp4 : IsCoprime (B*H) 4 := by simpa using sp.two.pow_right (n:=2)
  obtain ⟨j,hj⟩ := sp.sqrt
  obtain ⟨q,hq⟩ := hj.symm.dvd
  have cj : IsCoprime (B*H) j := by
    obtain ⟨v,w,e⟩ := sp.three
    exact ⟨v+w*q,-w*j,by linear_combination e-w*hq⟩
  let a := j*K^2
  have ca : IsCoprime (B*H) a := by
    have c := s.copB.mul_left s.cop
    exact cj.mul_right c.pow_right
  obtain ⟨u,v,hv⟩ := s.hs.three
  obtain ⟨b₀,hb,hh⟩ := NormLift.crt ch a (v*a)
  obtain ⟨t,ht,h4⟩ := NormLift.crt cp4 b₀ (K^2)
  have t4 : K^2 ≡ t [ZMOD 4] := h4
  obtain ⟨r,hr⟩ := (hb.trans (ht.of_dvd (dvd_mul_right _ _))).dvd
  obtain ⟨w,hw⟩ := (hh.trans (ht.of_dvd (dvd_mul_left _ _))).dvd
  have he : 3*t-a=H*(3*w-u*a) := by linear_combination 3*hw+a*hv
  have ct : IsCoprime (B*H) t := by
    apply IsCoprime.mul_left
    · obtain ⟨x,y,e⟩ := ca.of_mul_left_left
      exact ⟨x-r*y,y,by linear_combination e+y*hr⟩
    · obtain ⟨x,y,e⟩ := ca.of_mul_left_right
      exact ⟨x-(3*w-u*a)*y,3*y,by linear_combination e+y*he⟩
  let C := K^4+8*b*K*H^3
  have ha : a^2+3*K^4=B*H*q*K^4 := by
    unfold a
    linear_combination K^4*hq
  have db : B ∣ C+3*t^2 := by
    refine ⟨-8*K+3*(t+a)*r+3*H*q*K^4,?_⟩
    unfold C
    linear_combination 8*K*s.e+3*(t+a)*hr+3*ha
  have dh : H ∣ C+3*t^2 := by
    apply s.hs.three.dvd_of_dvd_mul_left
    refine ⟨24*b*K*H^2+(3*t+a)*(3*w-u*a)+B*q*K^4,?_⟩
    unfold C
    linear_combination (3*t+a)*he+ha
  have d4 : 4 ∣ C+3*t^2 := by
    obtain ⟨y,hy⟩ := t4.dvd
    refine ⟨K^4+2*b*K*H^3+6*K^2*y+12*y^2,?_⟩
    unfold C
    linear_combination 3*(t+K^2+4*y)*hy
  obtain ⟨z,hz⟩ := cp4.symm.mul_dvd d4 (ch.mul_dvd db dh)
  exact ⟨C,4*(B*H),t,z,s,rfl,rfl,t4,ct,hz.symm⟩

theorem Chart.move (c : Chart b H K B C D t z) (r : ℤ) :
    Chart b H K B C D (t+D*r) (val D t z r) := by
  refine ⟨c.s,c.ce,c.de,?_,?_,?_⟩
  · apply c.t4.trans
    exact Int.modEq_iff_dvd.mpr ⟨B*H*r,by linear_combination r*c.de⟩
  · obtain ⟨x,y,e⟩ := c.cp
    exact ⟨x-4*y*r,y,by linear_combination e+y*r*c.de⟩
  · unfold val
    linear_combination c.e

theorem Chart.positive (c : Chart b H K B C D t z) : 0<D := by
  rw [c.de]
  exact mul_pos (by decide) (mul_pos c.s.bpos c.s.hpos)

private theorem mod_two : ∀ b z K : ZMod 2,
    K^3-b=1 → z=K^4 → z^3-b=1 := by decide +kernel

theorem Chart.parity (c : Chart b H K B C D t z) : (z^3-b)%2=1 := by
  obtain ⟨v,hv⟩ := c.t4.dvd
  have he : B*H*z=K^4+2*(b*K*H^3+3*K^2*v+6*v^2) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination c.e-z*c.de+c.ce+3*(t+K^2+4*v)*hv
  have hb := congrArg (fun x : ℤ => (x:ZMod 2)) c.s.e.symm
  have hz := congrArg (fun x : ℤ => (x:ZMod 2)) he
  push_cast at hb hz
  rw [Split.at_two c.s.bs,Split.at_two c.s.hs,one_mul,one_mul,
    show (2:ZMod 2)=0 by decide,zero_mul,add_zero] at hz
  rw [Split.at_two c.s.bs,Split.at_two c.s.hs,one_pow,mul_one] at hb
  have h : z^3-b ≡ 1 [ZMOD ((2:ℕ):ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    push_cast
    exact mod_two _ _ _ hb hz
  exact h

#print axioms Seed.make_chart
#print axioms Chart.move
#print axioms Chart.parity

end ThreeCubesResearch.CRSplit.Full
