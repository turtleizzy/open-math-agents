module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ThreeCubesResearch.EvenQuadraticLineResidual

public def red4 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4∣8) (ZMod 4)

/-- At a primitive boundary direction with its odd entries first and second,
the invariant A and tangent polar B cannot both vanish modulo eight. -/
public theorem tangent_unit_bound :
    ∀ x y z c : ZMod 8, let n := x^3+y^3+z^3
      (n=2 ∨ n=4 ∨ n=6) → x+y+(2*c)^2*z≠0 := by decide +kernel

/-- Vanishing of B modulo four forces the first two affine coordinates to be odd. -/
public theorem squares_at_four :
    ∀ x y z : ZMod 8, let n := x^3+y^3+z^3
      (n=2 ∨ n=4 ∨ n=6) → red4 (x+y)=0 →
        red4 (x^2)=1 ∧ red4 (y^2)=1 ∧ red4 (z^2)=0 := by decide +kernel

/-- Given that residue shape, C equals A modulo four. -/
public theorem polar_at_four {a b c x y z : ZMod 4}
    (ha : a^2=1) (hb : b^2=1) (hc : c^2=0)
    (hx : x^2=1) (hy : y^2=1) (hz : z^2=0) :
    a*x^2+b*y^2+c*z^2=a^3+b^3+c^3 := by
  linear_combination a*hx+b*hy+c*hz-a*ha-b*hb-c*hc

public theorem polar_at_two (a b c x y z : ZMod 2) :
    a*x^2+b*y^2+c*z^2=a^2*x+b^2*y+c^2*z := by decide +revert

/-- The reciprocal polynomial of the two residual intersections on a line
through the old integral point. Its two nonleading coefficients are A and 3B. -/
public theorem reciprocal {K : Type*} [CommRing K] (x y z a b c t : K) :
    (t*x+a)^3+(t*y+b)^3+(t*z+c)^3-t^3*(x^3+y^3+z^3) =
    (3*(a*x^2+b*y^2+c*z^2))*t^2+
      3*(a^2*x+b^2*y+c^2*z)*t+(a^3+b^3+c^3) := by ring

public def traceCubic {K : Type*} [CommRing K] (a b c : K) : K :=
  a^3+2*b^3-36*b*c^2

/-- A primitive cone point can only have its third coefficient odd. -/
public theorem trace_zero_parity :
    ∀ a b c : ZMod 4, traceCubic a b c=0 → a^2=0 ∧ b^2=0 := by decide +kernel

/-- If an integral conjugate trace cube sum is even but not eight-divisible,
its rational component is even and its quadratic real component is odd.
The middle even nonzero residue cannot occur at all. -/
public theorem trace_even_residues :
    ∀ u v w : ZMod 8, let n := traceCubic u v w
      (n=2 ∨ n=4 ∨ n=6) → (2∣u.val) ∧ v^2=1 ∧ n≠4 := by decide +kernel

/-- The polar at a primitive boundary direction has exact residue four. -/
public theorem trace_tangent_residue :
    ∀ b c v : ZMod 8, (2∣b.val) → c^2=1 → v^2=1 →
      2*(b^2-6*c^2)*v=4 := by decide +kernel

public theorem split_trace_form {K : Type*} [CommRing K] (u v w a b c s : K)
    (hs : s^2+6=0) :
    u^3+(v+s*w)^3+(v-s*w)^3=traceCubic u v w ∧
      a^2*u+(b+s*c)^2*(v+s*w)+(b-s*c)^2*(v-s*w)=
        a^2*u+2*(b^2-6*c^2)*v-24*b*c*w := by
  dsimp [traceCubic]
  constructor
  · linear_combination 6*v*w^2*hs
  · linear_combination (2*c^2*v+4*b*c*w)*hs

#print axioms trace_zero_parity
#print axioms trace_even_residues
#print axioms trace_tangent_residue
#print axioms split_trace_form
#print axioms tangent_unit_bound
#print axioms squares_at_four
#print axioms polar_at_four
#print axioms polar_at_two
#print axioms reciprocal
end ThreeCubesResearch.EvenQuadraticLineResidual
