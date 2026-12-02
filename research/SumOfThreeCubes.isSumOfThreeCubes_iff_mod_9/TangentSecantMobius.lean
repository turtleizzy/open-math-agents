module

public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.TangentSecantMobius

variable {R : Type*} [CommRing R]

public abbrev Parameter (R : Type*) := R × R

public def q (h s : R) (x : Parameter R) := x.1^2 + h*x.1*x.2 + s*x.2^2
public def cform (c d : R) (x : Parameter R) := x.2^2 * (c*x.1 + d*x.2)
public def delta (h s c d : R) := d^2 - h*c*d + s*c^2
public def m (h s c d : R) := h*d - s*c
public def e (h s c d : R) := h*m h s c d - s*d

public def b (k l m : R) (x y : Parameter R) :=
  k*x.1*y.1 + l*(x.1*y.2 + x.2*y.1) + m*x.2*y.2

public def third (h s c d : R) (x y : Parameter R) : Parameter R :=
  (b d (m h s c d) (e h s c d) x y, -b c d (m h s c d) x y)

public def wedge (x y : Parameter R) := x.1*y.2-x.2*y.1

public def plane (h s c d : R) (x : Parameter R) : R × R × R :=
  (x.1*q h s x, x.2*q h s x, -cform c d x)

@[expose] public def determinant (x y z : R × R × R) :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) -
  x.2.1*(y.1*z.2.2-y.2.2*z.1) +
  x.2.2*(y.1*z.2.1-y.2.1*z.1)

public theorem collinearity (h s c d : R) (x y z : Parameter R) :
    determinant (plane h s c d x) (plane h s c d y) (plane h s c d z) =
    wedge x y * wedge y z * wedge z x * wedge (third h s c d x y) z := by
  simp only [determinant,plane,q,cform,wedge,third,b,m,e]
  ring

public theorem smooth_third (h s c d : R) (x y : Parameter R) :
    q h s (third h s c d x y) = delta h s c d * q h s x * q h s y := by
  simp only [q,third,delta,b,m,e]
  ring

public theorem matrix_determinant (h s c d : R) (x y z : Parameter R) :
    wedge (third h s c d x y) (third h s c d x z) =
    -(delta h s c d * q h s x) * wedge y z := by
  simp only [wedge,third,delta,q,b,m,e]
  ring

public theorem involution (h s c d : R) (x y : Parameter R) :
    third h s c d x (third h s c d x y) =
    (delta h s c d * q h s x * y.1, delta h s c d * q h s x * y.2) := by
  apply Prod.ext <;> simp only [third,b,m,e,delta,q] <;> ring

public theorem contact_quadratic (h s c d : R) (x y : Parameter R) :
    wedge (third h s c d y y) x =
    (c*x.1+d*x.2)*y.1^2 + 2*(d*x.1+m h s c d*x.2)*y.1*y.2 +
      (m h s c d*x.1+e h s c d*x.2)*y.2^2 := by
  simp only [third,wedge,b,m,e]
  ring

public theorem contact_discriminant (h s c d : R) (x : Parameter R) :
    (d*x.1+m h s c d*x.2)^2 -
      (c*x.1+d*x.2)*(m h s c d*x.1+e h s c d*x.2) = delta h s c d*q h s x := by
  simp only [m,e,delta,q]
  ring

end ThreeCubesResearch.TangentSecantMobius
#print axioms ThreeCubesResearch.TangentSecantMobius.collinearity
#print axioms ThreeCubesResearch.TangentSecantMobius.smooth_third
#print axioms ThreeCubesResearch.TangentSecantMobius.matrix_determinant
#print axioms ThreeCubesResearch.TangentSecantMobius.involution
#print axioms ThreeCubesResearch.TangentSecantMobius.contact_quadratic
#print axioms ThreeCubesResearch.TangentSecantMobius.contact_discriminant
