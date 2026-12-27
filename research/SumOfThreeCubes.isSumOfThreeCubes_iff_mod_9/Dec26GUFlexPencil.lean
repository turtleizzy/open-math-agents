import Dec26GUFlexContent

/-! A union of integral binary cubic forms with a parity condition.
Changing the Bézout solution preserves the represented values. -/
namespace ThreeCubesResearch.GUFlex
open SumOfThreeCubes

variable {s x D A d b X Y R e n q B m r u t : ℤ}

def Binary (n : ℤ) : Prop :=
  ∃ A d b X Y u r : ℤ, Seed A d b X Y ∧ IsCoprime (2*X+Y) (b*d) ∧
    IsCoprime u r ∧ u*X=d^2*r ∧
    ∀ α δ : ℤ, (2*X+Y)*α+b*d*δ= -r*A^2 →
      ∃ t k : ℤ, 2∣(δ*t-(2*X+Y)*k)-u*t ∧
        4*n=4*(α*t+b*d*k)^3+(u*t)^3+3*u*t*(δ*t-(2*X+Y)*k)^2

private theorem line_param (cp : IsCoprime B m) (nm : m≠0)
    (hl : m*D+B*x+r*t*A^2=0)
    {α δ : ℤ} (base : B*α+m*δ= -r*A^2) :
    ∃ k : ℤ, x=α*t+m*k ∧ D=δ*t-B*k := by
  have h : m∣x-α*t := by
    apply cp.symm.dvd_of_dvd_mul_right
    exact ⟨δ*t-D,by linear_combination hl-t*base⟩
  obtain ⟨k,hk⟩ := h
  refine ⟨k,by linear_combination hk,?_⟩
  apply mul_left_cancel₀ nm
  linear_combination hl-t*base-B*hk

theorem Hit.param (p : Hit s x D A d b X Y R) (cp : IsCoprime (2*X+Y) (b*d)) :
    ∃ u r t : ℤ, IsCoprime u r ∧ u*X=d^2*r ∧ s=u*t ∧
      ∀ α δ : ℤ, (2*X+Y)*α+b*d*δ= -r*A^2 →
        ∃ k : ℤ, x=α*t+b*d*k ∧ D=δ*t-(2*X+Y)*k := by
  obtain ⟨f,u,r,c,hd,hx⟩ := Dec26GU.normalize (d^2) X
  have ne : f*u≠0 := hd.symm.trans_ne (pow_ne_zero 2 p.nd.ne')
  have e : s*r=u*R := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul ne)
    linear_combination p.multiple-s*hx+R*hd
  have dv : u∣s := c.dvd_of_dvd_mul_right ⟨R,e⟩
  obtain ⟨t,ht⟩ := dv
  have hR : R=r*t := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul ne)
    linear_combination -e+r*ht
  refine ⟨u,r,t,c,by linear_combination u*hx-r*hd,ht,fun α δ h => ?_⟩
  exact line_param cp (mul_ne_zero p.nb.ne' p.nd.ne')
    (by linear_combination p.line-A^2*hR) h

theorem binary_of_reduced (red : LevelReduced n) (h : IsSumOfThreeCubes n) :
    Binary n := by
  obtain ⟨y,z,x,level,_,hd,nx,nt⟩ := Flex.ordered h
  obtain ⟨A,d,b,X,Y,R,p⟩ := make_hit (s:=y+z) nx (sub_ne_zero.mpr hd) nt
  have cp := p.cp (q:=y^2-y*z+z^2) (by linear_combination level) red
  obtain ⟨u,r,t,c,hx,hs,hp⟩ := p.param cp
  refine ⟨A,d,b,X,Y,u,r,p.toSeed,cp,c,hx,fun α δ ha => ?_⟩
  obtain ⟨k,hx,hD⟩ := hp α δ ha
  refine ⟨t,k,by rw [←hD,←hs];exact ⟨-z,by ring⟩,?_⟩
  rw [←hD,←hx,show 3*u*t=3*(u*t) by ring,←hs]
  linear_combination 4*level

theorem Binary.extract (p : Binary n) : IsSumOfThreeCubes n := by
  obtain ⟨A,d,b,X,Y,u,r,_,⟨i,j,h⟩,_,_,values⟩ := p
  obtain ⟨t,k,par,eq⟩ := values (-r*A^2*i) (-r*A^2*j)
    (by linear_combination -r*A^2*h)
  obtain ⟨z,hz⟩ := par
  refine ⟨(-r*A^2*i)*t+b*d*k, u*t+z, -z,?_⟩
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination eq+3*u*t*((-r*A^2*j)*t-(2*X+Y)*k+u*t+2*z)*hz

theorem binary_iff (red : LevelReduced n) : IsSumOfThreeCubes n ↔ Binary n :=
  ⟨binary_of_reduced red, Binary.extract⟩

#print axioms Hit.param
#print axioms binary_iff
end ThreeCubesResearch.GUFlex
