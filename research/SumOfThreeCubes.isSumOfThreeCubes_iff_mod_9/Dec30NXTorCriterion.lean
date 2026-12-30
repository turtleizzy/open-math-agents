import Dec30NXTorDensity

/-! The primitive toric cube-ratio criterion is pointwise exact after removing a common cube factor and the two-cube case. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

def Good (m : ℤ) :=
  ∃ a b c d : ℤ, Row m a b c d ∧ Primitive a b c ∧ d≠0 ∧ Trivial a b

theorem criterion (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    (∃ x y : ℤ, x^3+y^3=n) ∨ ∃ g m : ℤ, 0<g ∧ n=g^3*m ∧ Good m := by
  constructor
  · rintro ⟨x,y,z,h⟩
    by_cases hx : x=0
    · left; exact ⟨y,z,by simpa [hx] using h⟩
    by_cases hy : y=0
    · left; exact ⟨x,z,by simpa [hy] using h⟩
    by_cases hz : z=0
    · left; exact ⟨x,y,by simpa [hz] using h⟩
    obtain ⟨g,i,j,k,hg,hi,hj,hk,p⟩ := normalize hy x z
    have inz : i≠0 := by intro e;rw [e,mul_zero] at hi;exact hx hi
    have jnz : j≠0 := by intro e;rw [e,mul_zero] at hj;exact hy hj
    have knz : k≠0 := by intro e;rw [e,mul_zero] at hk;exact hz hk
    have q : Good (i^3+j^3+k^3) := by
      refine ⟨i^3,j^3,k^3,i*j*k,⟨rfl,by ring⟩,p.cube,by positivity,⟨(i:ℚ)/j,?_⟩⟩
      push_cast
      field_simp
    have he : n=g^3*(i^3+j^3+k^3) := by rw [←h,hi,hj,hk];ring
    right
    rcases lt_or_gt_of_ne hg with u|u
    · obtain ⟨a,b,c,d,r,s,t,v⟩ := q
      obtain ⟨i',j',k',e⟩ := s
      obtain ⟨w,hw⟩ := v
      refine ⟨-g,-(i^3+j^3+k^3),by omega,by linear_combination he,
        -a,-b,-c,-d,r.neg,⟨-i',-j',-k',by linear_combination e⟩,
        neg_ne_zero.mpr t,w,?_⟩
      push_cast
      linear_combination -hw
    exact ⟨g,_,u,he,q⟩
  rintro (⟨x,y,h⟩|⟨g,m,_,he,a,b,c,d,p,q,hd,r⟩)
  · exact ⟨x,y,0,by simpa using h⟩
  obtain ⟨x,y,z,t⟩ := p.solve hd q r
  exact ⟨g*x,g*y,g*z,by linear_combination g^3*t-he⟩

#print Good
#check criterion
#print axioms criterion
end Toric

end ThreeCubesResearch.NX
