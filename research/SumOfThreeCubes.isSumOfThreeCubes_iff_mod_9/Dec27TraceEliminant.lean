import Mathlib.Tactic

/-! An elementary test excluding a parabola through a base torsion point
and three conjugates approaching the point at infinity. -/
namespace ThreeCubesResearch.CoordTrace

section
variable {K : Type*} [CommRing K]

def resultantTest (c u v w d : K) : K :=
  c^6*(256*u*v*w^2-64*v^3*w-512*w^3*d)+
  c^4*(64*u^3*w-16*u^2*v^2-32*u*v*w*d-192*w^2*d^2)+
  c^2*(-8*u*v*d^2-24*w*d^3)-d^4

theorem reciprocal (a b c x : K) :
    (a*x^2+b*x+c)^2-x^3-c^2 =
    x*(2*b*c+(b^2+2*a*c)*x+(2*a*b-1)*x^2+a^2*x^3) := by
  ring

set_option maxHeartbeats 1600000 in
theorem test_zero (a b c : K) :
    resultantTest c (b^2+2*a*c) (2*a*b-1) (a^2) (2*b*c)=0 := by
  unfold resultantTest
  ring

theorem test_at_zero (c : K) : resultantTest c 0 0 0 1= -1 := by
  simp [resultantTest]

theorem norm_cube (a b c x y z : K)
    (h1 : x+y+z=a^2) (h2 : x*y+y*z+z*x= -2*a*b)
    (h3 : x*y*z=b^2-c^2) :
    (a*x+b+c)*(a*y+b+c)*(a*z+b+c)=(b+c)^3 := by
  linear_combination a*(b+c)^2*h1+a^2*(b+c)*h2+a^3*h3

end

theorem normalized {K : Type*} [Field K] {a b c : K} (hd : 2*b*c≠0) :
    resultantTest c ((b^2+2*a*c)/(2*b*c)) ((2*a*b-1)/(2*b*c)) (a^2/(2*b*c)) 1=0 := by
  let d := 2*b*c
  have hom (u v w : K) : resultantTest c (u/d) (v/d) (w/d) 1 =
      resultantTest c u v w d/d^4 := by
    have hn : d≠0 := hd
    unfold resultantTest
    field_simp
  rw [hom,test_zero]
  exact zero_div _

theorem labels : ∀ a b c : ZMod 3, a+b+c=0 →
    a=b ∧ b=c ∨ a≠b ∧ b≠c ∧ c≠a := by decide

#print axioms normalized
#print axioms norm_cube
#print axioms labels

end ThreeCubesResearch.CoordTrace
