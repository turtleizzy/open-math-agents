import Dec30NXUCRT

/-! An integral numerator formula repeatedly increases the power of three in the denominators. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

def c6 (u : ℤ) := 16*u^4*(u^2+4)

def X₃ (a c : ℤ) := a^9-96*c*a^6+48*c^2*a^3+64*c^3
def Y₃ (a c : ℤ) := (a^3-8*c)*(a^9+228*c*a^6+48*c^2*a^3+64*c^3)
def Z₃ (a c : ℤ) := a*(a^3+4*c)

theorem tripling (a c : ℤ) :
    X₃ a c ^3+c*(3*Z₃ a c)^6=(a^3+c)*Y₃ a c ^2 := by
  unfold X₃ Y₃ Z₃
  ring

structure Point (c a b l : ℤ) : Prop where
  eq : a^3+c*l^6=b^2
  unit : ¬3∣a
  den : l≠0
  three : 3∣l

variable {c a b l u m : ℤ}

theorem Point.step (i : Point c a b l) :
    Point c (X₃ a (c*l^6)) (b*Y₃ a (c*l^6)) (3*l*Z₃ a (c*l^6)) := by
  have v : ¬3∣a^3+4*(c*l^6) := by
    intro t
    have h : 3∣4*(c*l^6) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow i.three (by decide)) _) _
    exact i.unit (Int.prime_three.dvd_of_dvd_pow (show 3∣a^3 by omega))
  have j : a≠0 := by have := i.unit;omega
  have k : a^3+4*(c*l^6)≠0 := fun q => v (by rw [q];simp)
  refine ⟨?_,?_,mul_ne_zero (mul_ne_zero (by decide) i.den) (mul_ne_zero j k),?_⟩
  · linear_combination tripling a (c*l^6)+Y₃ a (c*l^6)^2*i.eq
  · intro t
    apply i.unit
    apply Int.prime_three.dvd_of_dvd_pow (n:=9)
    obtain ⟨z,p⟩ := i.three
    obtain ⟨w,q⟩ := t
    unfold X₃ at q
    rw [p] at q
    exact ⟨w+32*c*(3*z)^6*a^6-16*(c*(3*z)^6)^2*a^3-64*3^17*c^3*z^18,by
      linear_combination q⟩
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem start_curve (i : ¬3∣u) (q : (u-m^3)^2=4) (t : m≠0) (z : 3∣m) :
    Point (c6 u) (4*u^2) (4*u^2*(4+u*m^3)) m := by
  refine ⟨?_,?_,t,z⟩
  · unfold c6
    linear_combination 64*u^4*q
  exact fun h => i (Int.prime_three.dvd_of_dvd_pow
    ((Int.prime_three.dvd_or_dvd h).resolve_left (by decide)))

#print axioms tripling
#print axioms Point.step
#print axioms start_curve
end Tangent

end ThreeCubesResearch.NX
