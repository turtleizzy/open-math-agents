import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact finite signed-divisor criterion for integral points of any
fixed plane through a rational flex at infinity of a three-cubes surface. -/
namespace ThreeCubesResearch.FlexPlaneDivisors

theorem divisor {n a b c x y z : ℤ} (sol : x^3+y^3+z^3=n)
    (plane : a*(y+z)+b*x=c) : y+z ∣ n*b^3-c^3 := by
  refine ⟨b^3*(y^2-y*z+z^2)-a*(c^2+c*(b*x)+(b*x)^2),?_⟩
  rw [←plane,←sol]
  ring

theorem square_iff (n x s : ℤ) :
    (∃ y z : ℤ, y+z=s ∧ x^3+y^3+z^3=n) ↔
    ∃ t : ℤ, 2∣s-t ∧ 3*s*t^2=4*(n-x^3)-s^3 := by
  constructor
  · rintro ⟨y,z,rfl,sol⟩
    refine ⟨y-z,⟨z,by ring⟩,?_⟩
    rw [←sol]
    ring
  · rintro ⟨t,⟨z,hz⟩,h⟩
    have ht : t=s-2*z := by linarith
    subst t
    refine ⟨s-z,z,by ring,?_⟩
    have e : 4*(x^3+(s-z)^3+z^3)=4*n := by linear_combination h
    linarith

theorem fiber_iff (n a b c : ℤ) :
    (∃ x y z : ℤ, a*(y+z)+b*x=c ∧ x^3+y^3+z^3=n) ↔
    ∃ s x t : ℤ, s∣n*b^3-c^3 ∧ a*s+b*x=c ∧ 2∣s-t ∧
      3*s*t^2=4*(n-x^3)-s^3 := by
  constructor
  · rintro ⟨x,y,z,p,h⟩
    obtain ⟨t,ht,he⟩ := (square_iff n x (y+z)).1 ⟨y,z,rfl,h⟩
    exact ⟨y+z,x,t,divisor h p,p,ht,he⟩
  · rintro ⟨s,x,t,_,p,ht,he⟩
    obtain ⟨y,z,h,hz⟩ := (square_iff n x s).2 ⟨t,ht,he⟩
    exact ⟨x,y,z,h.symm ▸ p,hz⟩

#print axioms fiber_iff
end ThreeCubesResearch.FlexPlaneDivisors
