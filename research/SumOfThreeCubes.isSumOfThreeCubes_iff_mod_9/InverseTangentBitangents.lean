module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial identities for the inverse tangent at a point on a diagonal cubic.
Multiplication of the three bitangent lines in each tritangent plane gives a square
on the quartic, up to the scalars displayed below. -/

namespace ThreeCubesResearch.InverseTangentBitangents
variable {K : Type*} [CommRing K]

public def cubic (a b c : K) := a^3+b^3+c^3
public def first (a b c x y z : K) := a^2*x+b^2*y+c^2*z
public def second (a b c x y z : K) := a*x^2+b*y^2+c*z^2
public def quad (l m f w r : K) := 3*w^2*l-3*w*r*m+r^2*f

public theorem branch_square (l m f w r : K) (h : 4*l*f=3*m^2) :
    4*l*quad l m f w r=3*(2*w*l-r*m)^2 := by
  unfold quad
  linear_combination r^2*h

public theorem branch_square_other (l m f w r : K) (h : 4*l*f=3*m^2) :
    4*f*quad l m f w r = (2*r*f-3*w*m)^2 := by
  unfold quad
  linear_combination 3*w^2*h

public theorem fiber_betas (a b c x y z : K) :
    ((b+c)*x-a*(y+z))^3+cubic a b c*(y+z)^3 =
      (b+c)*quad (first a b c x y z) (second a b c x y z) (cubic x y z) (y+z) (b+c) := by
  unfold first second cubic quad
  ring

public theorem fiber_etas (a b c d x y z : K) (h : cubic a b c=d^3) :
    (b*x-(a-d)*y)^3+(c*x-(a-d)*z)^3 =
      -(a-d)*quad (first a b c x y z) (second a b c x y z) (cubic x y z) x (a-d) := by
  simp only [first, second, cubic, quad] at *
  linear_combination x^3*h

public def mixedLine (a b c d x y z : K) := (b+c)*x-(a-d)*(y+z)

public theorem mixed_plane (a b c d x y z : K) (h : cubic a b c=d^3) :
    3*mixedLine a b c d x y z*mixedLine b c a d y z x*mixedLine c a b d z x y =
      (a+b+c-d)*quad (first a b c x y z) (second a b c x y z) (cubic x y z)
        (x+y+z) (a+b+c-d) := by
  simp only [mixedLine, first, second, cubic, quad] at *
  linear_combination -(x+y+z)^3*h

public theorem direction_of_inverse (a b c x y z : K)
    (h : cubic (a+x) (b+y) (c+z)=cubic a b c)
    (t : first (a+x) (b+y) (c+z) x y z=0) :
    4*first a b c x y z*cubic x y z = 3*(second a b c x y z)^2 := by
  have m : second a b c x y z = -2*first a b c x y z := by
    simp only [first, second, cubic] at *
    linear_combination h-t
  have f : cubic x y z = 3*first a b c x y z := by
    simp only [first, second, cubic] at *
    linear_combination 3*t-2*h
  rw [m,f]
  ring

@[expose] public def reduceEight : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) _

public theorem dyadic_direction : ∀ x y z : ZMod 8,
    ¬ (reduceEight x=0 ∧ reduceEight y=0 ∧ reduceEight z=0) →
    4*first (-36) 19 35 x y z*cubic x y z = 3*(second (-36) 19 35 x y z)^2 →
    reduceEight x=1 ∧ reduceEight y=0 ∧ reduceEight z=0 := by decide +kernel

/-- In the algebra (Z/2)[α]/(α³), a square has zero linear coefficient.
Multiplying by either 1 or 1+α² preserves this obstruction. -/
public theorem dyadic_linear_coefficient (a b m : ZMod 2) : m*(a*b+b*a)=0 := by
  have h : ∀ x y : ZMod 2, x*y+y*x=0 := by decide +kernel
  rw [h a b, mul_zero]

end ThreeCubesResearch.InverseTangentBitangents
