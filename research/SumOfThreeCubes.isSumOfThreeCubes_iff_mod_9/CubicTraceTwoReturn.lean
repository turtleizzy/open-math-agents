module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ThreeCubesResearch.CubicTraceTwoReturn

public def H₀ {R : Type*} [CommRing R] (x u v c g : R) :=
  2*x+v-6*((2*x+v)*g^2+x*c^2)-12*u*g
public def H₁ {R : Type*} [CommRing R] (u v c g : R) :=
  u*(1-6*g^2+6*c^2)-2*v*g
public def J₀ {R : Type*} [CommRing R] (x u v c g : R) :=
  -2*x*v-v^2-6*u^2-12*x*u*(g+c)
public def J₁ {R : Type*} [CommRing R] (x u v c g : R) :=
  (x^2-6*u^2)*(g-c)+(x+v)^2*g+2*x*u

/-- Coefficients in the first ordinary chord after permuting the Fermat direction. -/
public theorem chord_coefficients {R : Type*} [CommRing R] (x u v c g w : R)
    (hw : w^2+6=0) :
    (x+w*u)*(1+w*g)^2+(x-w*u)*(-w*c)^2+(x+v)*(-1+w*g)^2 =
      H₀ x u v c g+w*H₁ u v c g ∧
    (x+w*u)^2*(1+w*g)+(x-w*u)^2*(-w*c)+(x+v)^2*(-1+w*g) =
      J₀ x u v c g+w*J₁ x u v c g := by
  dsimp [H₀,H₁,J₀,J₁]
  constructor
  · linear_combination ((2*x+v)*g^2+x*c^2+2*u*g+w*u*(g^2-c^2))*hw
  · linear_combination (u^2+2*x*u*(g+c)+w*u^2*(g-c))*hw

public theorem residual {R : Type*} [CommRing R] (x u v c g A B w : R) (hw : w^2+6=0) :
    x+w*u+(A+w*B)*(1+w*g) = x+A-6*B*g+w*(u+B+A*g) ∧
    x-w*u+(A+w*B)*(-w*c) = x+6*B*c+w*(-u-A*c) ∧
    x+v+(A+w*B)*(-1+w*g) = x+v-A-6*B*g+w*(-B+A*g) := by
  constructor
  · linear_combination B*g*hw
  constructor
  · linear_combination -B*c*hw
  · linear_combination B*g*hw

/-- Depth zero at 2. Units modulo four square to one. -/
public theorem depth_zero_mod_four :
    ∀ x u c g : ZMod 4, x^2=1 → u^2=1 → c^2=1 → g^2=1 →
      H₀ x u 0 c g=0 ∧ (H₁ u 0 c g)^2=1 ∧
      J₀ x u 0 c g=2 ∧ (J₁ x u 0 c g)^2=1 := by decide +kernel

/-- The exact power of 2 that occurs in the second chord at positive depth. -/
public theorem positive_depth_mod_four :
    ∀ a b c : ZMod 4, a^2=1 → c^2=1 → b^2=0 → a+c=2 →
      a^3+b^3+c^3=2 := by decide +kernel

/-- The normalized affine Fermat directions extend to a linear map on the
projective Mordell model, including at torsion and the point at infinity. -/
public theorem projective_direction {R : Type*} [CommRing R] (X Y W w : R)
    (hw : w^2+6=0) (curve : Y^2*W=X^3+2*W^3) :
    (Y-w*W)^3+(-w*X)^3+(-Y-w*W)^3=0 := by
  linear_combination -6*w*curve-w*(2*W^3+X^3)*hw

/-- The new even-target branch has only these two possibilities at an odd
boundary pair and an integral affine triple of cube sum 4 modulo 8. -/
public theorem even_level_polar :
    ∀ x y z c : ZMod 8, x^3+y^3+z^3=4 → x+y+(2*c)^2*z≠0 := by decide +kernel

public def red4 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4∣8) (ZMod 4)

public theorem even_level_square_pairs :
    ∀ x y z : ZMod 8, x^3+y^3+z^3=4 → red4 (x+y)=0 →
      red4 (x^2)=1 ∧ red4 (y^2)=1 ∧ red4 (z^2)=0 := by decide +kernel

/-- The three Richmond numerators cannot all coincide in characteristic away
from three. This Bézout identity has the smaller constant 9. -/
public theorem richmond_separation {R : Type*} [CommRing R] (u : R) :
    (-5*u^2-19*u+1)*((3*u-1-u^3)-(u^3+1))+
    (10*u^2+8*u-11)*(3*u*(1-u)-(u^3+1))=9 := by ring

public theorem richmond_opposite {R : Type*} [CommRing R] (u : R) :
    ((-u)^2-(-u)+1)-(u^2-u+1)=2*u := by ring

#print axioms even_level_polar
#print axioms even_level_square_pairs
#print axioms richmond_separation
#print axioms richmond_opposite
#print axioms chord_coefficients
#print axioms residual
#print axioms depth_zero_mod_four
#print axioms positive_depth_mod_four
#print axioms projective_direction
end ThreeCubesResearch.CubicTraceTwoReturn
