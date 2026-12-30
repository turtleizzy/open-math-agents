import Dec30SecBranch

/-! A polynomial in the input third coordinate cutting out the relevant fibers. -/
namespace ThreeCubesResearch.SecantMap

open GURotateSecant
set_option maxHeartbeats 780000

def fiber {R : Type*} [CommRing R] (n s l u z : R) :=
  2*(n-u*z^2)^2*((5*n+4*z^3)*u*z^2+n*(4*n+5*z^3))+
    s^3*(z^3-n)*(n+2*z^3)*(2*n+z^3)+9*l*s^2*n*z^3*(n+z^3)

def prod (n s u z : ℚ) := (n-u*z^2)/s

def ImageAt (n s l u z : ℚ) : Prop :=
  ∃ g h : ℚ, z^3=V n g h ∧ W n g h*s=3*g*n*(n+z^3) ∧
    z^2*u=n-B g h*s ∧ 3*z^3*l=Q n g h*s+P n g h

theorem eq_prod {n s u z : ℚ} (hs : s≠0) :
    n-prod n s u z*s=z^2*u := by
  unfold prod
  field_simp
  ring

theorem at_prod {n s l u z : ℚ} (hs : s≠0) :
    ImageAt n s l u z ↔ ∃ g, Param n (z^3) (prod n s u z) g s l := by
  constructor
  · rintro ⟨g,h,hz,hw,hu,hl⟩
    refine ⟨g,h,hz,?_,hw,hl⟩
    apply mul_right_cancel₀ hs
    linear_combination -hu-eq_prod (n:=n) (u:=u) (z:=z) hs
  rintro ⟨g,h,hz,hb,hw,hl⟩
  exact ⟨g,h,hz,hw,by rw [← hb,eq_prod hs],hl⟩

theorem fiber_value {n s u z : ℚ} (l : ℚ) (hs : s≠0) :
    fiber n s l u z=s^2*elim n (z^3) (prod n s u z) s l := by
  unfold fiber elim prod
  field_simp
  ring

theorem fiber_zero {n s l u z : ℚ} (hs : s≠0) (hi : ImageAt n s l u z) :
    fiber n s l u z=0 := by
  obtain ⟨g,hp⟩ := (at_prod hs).mp hi
  rw [fiber_value l hs,(invert hp).1,mul_zero]

theorem fiber_test {n s l u z : ℚ} (hn : n≠0) (hz : z^3+n≠0)
    (hs : s≠0) (h : s^3+3*s*l^2+4*u^3=4*n) :
    ImageAt n s l u z ↔
    fiber n s l u z=0 ∧ Test n (z^3) (prod n s u z) s l := by
  have he : surface n (z^3) (prod n s u z) s l=0 := by
    rw [surface,eq_prod hs]
    linear_combination z^6*h
  rw [at_prod hs,inverse_iff hn hz hs he,fiber_value l hs,
    mul_eq_zero,or_iff_right (pow_ne_zero 2 hs)]

#print axioms fiber_test

end ThreeCubesResearch.SecantMap
