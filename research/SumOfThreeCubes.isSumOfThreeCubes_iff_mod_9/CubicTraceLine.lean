module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.CubicTraceLine

/-- Cubing two affine functions of a trace-zero generator. -/
public theorem affine_sum {K : Type*} [CommRing K] (M N k t : K) :
    (M*t+k*N^2)^3+(N*t-k*M^2)^3 =
      (M^3+N^3)*(t^3+3*k^2*M*N*t+k^3*(N^3-M^3)) := by ring

/-- The two factors used for the multiplicity estimate, with R = g³h³. -/
public theorem two_factors {K : Type*} [CommRing K] (g h V : K) :
    let R := g^3*h^3
    (g^3+h^3)*(V+h^3-g^3)*g^6 = (g^6+R)*(V*g^3+R-g^6) := by
  dsimp
  ring

/-- The depressed cubic of the mixed trace-zero generator, with denominators cleared. -/
public theorem mixed_generator {K : Type*} [CommRing K] (t q v : K) :
    let s := t^3+q*t
    let U₃ := 3*t+v*(3*t^2+2*q)
    let P₃ := 3*q-q^2*v^2-9*s*v
    let V₂₇ := 2*q^3*v^3+18*q^2*v-27*q*s*v^2+27*s^2*v^3+27*s
    U₃^3+3*P₃*U₃=V₂₇ := by
  dsimp
  ring

/-- The only finite collisions of the roots are the two critical values and one extra value. -/
public theorem mixed_discriminant {K : Type*} [CommRing K] (s q v : K) :
    let P₃ := 3*q-q^2*v^2-9*s*v
    let V₂₇ := 2*q^3*v^3+18*q^2*v-27*q*s*v^2+27*s^2*v^3+27*s
    V₂₇^2+4*P₃^3=(729*s^2+108*q^3)*(1+q*v^2-s*v^3)^2 := by
  dsimp
  ring

/-- The scaled sum of the three mixed-generator coefficients at the exceptional values. -/
public theorem sum_at_collisions {K : Type*} [CommRing K] (q v : K) :
    v^2*(3*q-q^2*v^2)-3*(1+q*v^2)=-(q^2*v^4+3) := by ring

/-- The generator t² also has constant linear coefficient in its depressed cubic. -/
public theorem square_generator {K : Type*} [CommRing K] (t q : K) :
    let s := t^3+q*t
    let U₃ := 3*t^2+2*q
    U₃^3-3*q^2*U₃=27*s^2+2*q^3 := by
  dsimp
  ring

/-- Homogeneous generator coefficients for a direction that varies over the base. -/
public theorem varying_generator {K : Type*} [CommRing K] (t q a b : K) :
    let s := t^3+q*t
    let U₃ := 3*a*t+b*(3*t^2+2*q)
    let P₃ := 3*q*a^2-q^2*b^2-9*s*a*b
    let V₂₇ := 2*q^3*b^3+18*q^2*a^2*b-27*q*s*a*b^2+27*s^2*b^3+27*s*a^3
    U₃^3+3*P₃*U₃=V₂₇ := by
  dsimp
  ring

/-- The extra branch-collision polynomial has degree at most 3e+1. -/
public theorem varying_discriminant {K : Type*} [CommRing K] (s q a b : K) :
    let P₃ := 3*q*a^2-q^2*b^2-9*s*a*b
    let V₂₇ := 2*q^3*b^3+18*q^2*a^2*b-27*q*s*a*b^2+27*s^2*b^3+27*s*a^3
    V₂₇^2+4*P₃^3=(729*s^2+108*q^3)*(a^3+q*a*b^2-s*b^3)^2 := by
  dsimp
  ring

#print axioms affine_sum
#print axioms two_factors
#print axioms mixed_generator
#print axioms mixed_discriminant
#print axioms sum_at_collisions
#print axioms square_generator
#print axioms varying_generator
#print axioms varying_discriminant

end ThreeCubesResearch.CubicTraceLine
