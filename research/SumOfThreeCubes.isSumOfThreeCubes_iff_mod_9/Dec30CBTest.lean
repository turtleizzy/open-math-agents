import Dec30CBQuartic

/-! One quartic and one linear identity test integral outputs at a given toric row. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

variable {n a b d s h w x y z : ℤ}

theorem lift_test (sn : s≠0) (z0 : s*z=d) (ab : a≠b)
    (hh : s*(x+y)=h) (hw : s*(x-y)=w) (hz : h≠0) :
    Rank a b d s x y z ∧ x^3+y^3+z^3=n ↔
    quartic (a+b) ((a-b)^2) (n*s^3-d^3) h=0 ∧
      2*(a-b)*h*w=coef (a+b) ((a-b)^2) (n*s^3-d^3) h := by
  rw [← qt_iff (sub_ne_zero.mpr ab) hz,← hh,← hw,← z0]
  constructor
  · rintro ⟨r,e⟩
    exact ⟨by linear_combination 4*s^3*e,by linear_combination -4*r.det⟩
  rintro ⟨i,j⟩
  refine ⟨⟨sn,rfl,?_⟩,?_⟩
  · apply mul_left_cancel₀ (show (-4:ℤ)≠0 by decide)
    linear_combination j
  apply mul_left_cancel₀ (show 4*s^3≠0 by positivity)
  linear_combination i

theorem pair_divisor (e : x^3+y^3+z^3=n) : x+y ∣ n-z^3 :=
  ⟨x^2-x*y+y^2,by linear_combination -e⟩

theorem certificate (sn : s≠0) (z0 : s*z=d) (ab : a≠b) (nz : z^3≠n) :
    (∃ x y, Rank a b d s x y z ∧ x^3+y^3+z^3=n) ↔
    ∃ i j : ℤ, i ∣ n-z^3 ∧ 2 ∣ i-j ∧
      quartic (a+b) ((a-b)^2) (n*s^3-d^3) (s*i)=0 ∧
      2*(a-b)*(s*i)*(s*j)=coef (a+b) ((a-b)^2) (n*s^3-d^3) (s*i) := by
  constructor
  · rintro ⟨x,y,w,e⟩
    have ne : x+y≠0 := by
      intro h
      obtain ⟨m,hm⟩ := pair_divisor e
      rw [h,zero_mul] at hm
      exact nz (by omega)
    exact ⟨x+y,x-y,pair_divisor e,⟨y,by ring⟩,w.qt e ab ne⟩
  rintro ⟨i,j,divisor,⟨y,hy⟩,h,k⟩
  have ii : i≠0 := by
    rintro rfl
    rw [zero_dvd_iff] at divisor
    exact nz (by omega)
  refine ⟨i-y,y,(lift_test sn z0 ab ?_ ?_ (mul_ne_zero sn ii)).mpr ⟨h,k⟩⟩
  · ring
  linear_combination s*hy

#print axioms lift_test
#print axioms certificate

end ThreeCubesResearch.Bridge
