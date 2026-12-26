import Dec26LineNorm
import Mathlib.RingTheory.Int.Basic

/-! The rotated norm and the integral family obtained by the two elliptic curves.
The elliptic-curve arguments producing the integer data are on paper. -/
namespace ThreeCubesResearch.RaySufficiency.Rotation

open ThreeCubesResearch.CubicLine

theorem norm {A B D R V : ℤ} (h : A^2+3*B^2=D^2) :
    (A*R-3*B*V)^2+3*(B*R+A*V)^2=D^2*(R^2+3*V^2) := by
  linear_combination (R^2+3*V^2)*h

/-- After clearing the sextic, e is the denominator of the initial conic
parameter and D clears the denominator of the rotated trace. -/
theorem denominator {c e z n m A D : ℤ} (hc : IsCoprime c e)
    (h : (3*c^2*e*z-c^3-2*n*e^3)^2*D^2=m*e^3*(n*e^3-c^3)*A^2) :
    e^3 ∣ D^2 := by
  have cp : IsCoprime e (3*c^2*e*z-c^3-2*n*e^3) := by
    convert ((hc.symm.pow_right (n:=3)).neg_right).add_mul_right_right
      (3*c^2*z-2*n*e^2) using 1 <;> try rfl
    ring
  apply ((cp.pow_left (m:=3)).pow_right (n:=2)).dvd_of_dvd_mul_left
  rw [h]
  exact ⟨m*(n*e^3-c^3)*A^2, by ring⟩

theorem equalInitial {a b L r s T x y : ℤ} (hn : a*L*s^2 ≠ 0)
    (hL : 4*L^2=a^2+3*b^2) (ht : T^2 = -3*r^4-4*a*L^2*s^3*r)
    (hs : x+y=a*s) (hd : x-y=b*s) :
    Chart (r^3+a*L^2*s^3) x y r (-2*L*s) 0 r T ((a*L*s^2:ℤ):ℚ) := by
  have htQ : (T:ℚ)^2 = -3*(r:ℚ)^4-4*a*(L:ℚ)^2*s^3*r := by exact_mod_cast ht
  have hsQ : (x:ℚ)+y=(a:ℚ)*s := by exact_mod_cast hs
  constructor
  · exact_mod_cast hn
  · linear_combination s^2*hL - (x+y+a*s)*hs - 3*(x-y+b*s)*hd
  · push_cast
    linear_combination 3*htQ
  · push_cast
    rw [hsQ]
    ring
  · push_cast
    ring
  · push_cast
    ring

theorem oneHundredFive : Chart 105 (-7) 8 (-4) (-26) 0 (-4) 44 13 := by
  constructor <;> norm_num

theorem exact_rotation :
    (-1:ℤ)^2+3*15^2=26^2 ∧
    (-1)*(-26)-3*15*0=26*((-7:ℤ)+8) ∧
    15*(-26)+(-1)*0=26*((-7:ℤ)-8) := by norm_num

def X (t : ℤ) := 287+92286*t+9654876*t^2+328892724*t^3
def Y (t : ℤ) := 289+102654*t+11870064*t^2+447509772*t^3
def Z (t : ℤ) := -144-32508*t-1797228*t^2

theorem oneHundredEight (t : ℤ) :
    (Z t)^3+36*((X t)^2-X t*Y t+(Y t)^2)=108 ∧ 54 ∣ X t+Y t-36 := by
  unfold X Y Z
  constructor
  · ring
  · exact ⟨10+3610*t+398610*t^2+14377824*t^3, by ring⟩

#print axioms norm
#print axioms denominator
#print axioms equalInitial
#print axioms oneHundredFive
#print axioms exact_rotation
#print axioms oneHundredEight

end ThreeCubesResearch.RaySufficiency.Rotation
