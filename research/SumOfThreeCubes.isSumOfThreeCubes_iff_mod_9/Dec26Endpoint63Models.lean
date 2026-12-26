import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic identities and the affine pole tests for the local
models of the fixed-level pair-sum theorem. -/
namespace ThreeCubesResearch.Dec26Endpoint63Models

section
variable {K : Type*} [Field K]

theorem plane {x y z n : K} (h : x^3+y^3+z^3=n) :
    3*(x+y)*(x-y)^2+4*z^3=4*n-(x+y)^3 := by
  linear_combination 4*h

theorem twist {s w z n A B l r : K}
    (h : 3*s*w^2+4*z^3=4*n-s^3)
    (hl : l^6=432*(4*n-s^3)) (hnz : l ≠ 0)
    (hr : r^2=s) (ha : A*l^2=(-12)*z) (hb : B*l^3=36*r*w) :
    B^2=A^3+1 := by
  apply mul_right_cancel₀ (pow_ne_zero 6 hnz)
  calc
    B^2*l^6 = (B*l^3)^2 := by ring
    _ = (36*r*w)^2 := by rw [hb]
    _ = ((-12)*z)^3+l^6 := by
       linear_combination 1296*w^2*hr+432*h-hl
    _ = (A^3+1)*l^6 := by rw [← ha]; ring

theorem two_model {U V t : K} (ht : t^3=2) :
    (1+2*V)^2-((t^2*U)^3+1)=4*(V^2+V-U^3) := by
  linear_combination -(t^3+2)*U^3*ht

theorem three_model {U V l : K} (hl : l^4=3) :
    (l^3*V)^2-((l^2*U-1)^3+1)=l^6*(V^2-(U^3-l^2*U^2+U)) := by
  linear_combination (l^2*U-l^4*U^2)*hl

theorem cube_ratio {z n s w D a : K} (h : 3*s*w^2+4*z^3=D)
    (hd : D=4*n-s^3) (ha : a*D=3*s*w^2) :
    D*(1-a)=4*z^3 ∧ D+s^3=4*n := by
  constructor
  · linear_combination -ha-h
  · linear_combination hd

theorem ordinate_double {A B X Y m : K} (h : B^2=A^3+1)
    (hm : 2*B*m=3*A^2) (hx : X=m^2-2*A) (hy : Y=m*(A-X)-B) :
    8*B^3*Y=B^4+18*B^2-27 := by
  calc
    8*B^3*Y = 12*A*B^2*(2*B*m)-(2*B*m)^3-8*B^4 := by
      rw [hy,hx]; ring
    _ = B^4+18*B^2-27 := by
      rw [hm]
      linear_combination (-9*B^2+27*A^3-27)*h

theorem tangent_determinant {x y z n : K} (h : x^3+y^3+z^3=n) :
    (x*z^3+x^4)*(y*z^3+y^4)-(x^2*y^2)^2=n*x*y*z^3 := by
  linear_combination x*y*z^3*h

theorem tangent_polar {a b c d n : K} (h : a^3+b^3+c^3=n*d^3) :
    a*(b^2)^2+b*(-a^2)^2+c*0^2-n*d*1^2 =
      -a*b*c^3+d*(a*b*n*d^2-n) := by
  linear_combination a*b*h

theorem local_unit {x y z n l r t : K}
    (hn : l^3=n) (hr : x*r= -y) (ht : l*t=z) :
    -n*x*y*z=l^4*x^2*r*t := by
  rw [← hn,← ht,show y= -(x*r) by rw [hr,neg_neg]]
  ring

end

/-- Odd and dyadic pole functions, with a common positive denominator
cleared in all variables. -/
theorem odd_monotone (b c : ℤ) :
    Monotone (fun a : ℤ => max 0 (max (2*a-b) (3*a+c))) := by
  intro i j hij
  dsimp only
  omega

theorem two_monotone (b c u : ℤ) :
    Monotone (fun a : ℤ => max 0 (max (2*a-b) (max (u+c) (3*a+c)))) := by
  intro i j hij
  dsimp only
  omega

theorem three_congruence (j g w : ℤ) (hg : 0 ≤ g) (h : 0 < 2*j-2*g-1)
    (hv : 0 < 2*j-2*g-1+4*w) :
    g+2 ≤ 3*j ∧ 2 ≤ 1+j-g+2*w := by omega

theorem two_congruence (j g z : ℤ) (hg : 2 ≤ g)
    (h : 0 < 2+j-g) (hz : 3*z=g-2) :
    g < 3*j ∧ (3:ℤ) ∣ g-2 := by omega

/-- Recovering the pole in the original scale, with t the cube-root valuation,
e=h+t the initial normalized pole, and c the starting formal depth of the double. -/
theorem exact_deletion (t h r c : ℤ) (ht : 0 ≤ t) :
    max 0 (max 0 ((h+t+c)-(c+r))-t) = max 0 (h-r) := by omega

end ThreeCubesResearch.Dec26Endpoint63Models

#print axioms ThreeCubesResearch.Dec26Endpoint63Models.plane
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.twist
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.two_model
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.three_model
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.cube_ratio
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.ordinate_double
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.tangent_determinant
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.tangent_polar
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.local_unit
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.odd_monotone
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.two_monotone
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.three_congruence
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.two_congruence
#print axioms ThreeCubesResearch.Dec26Endpoint63Models.exact_deletion
