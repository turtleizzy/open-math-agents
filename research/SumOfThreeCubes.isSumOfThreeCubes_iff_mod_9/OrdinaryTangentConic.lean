import Mathlib.Tactic

/-! Algebraic parts of the construction of primitive tangent witnesses in prescribed progressions. -/
namespace ThreeCubesResearch.OrdinaryTangentConic

theorem parameterization {R : Type*} [CommRing R] (γ A B C d e : R) :
    let s := -A*d^2-B*d*e-C*e^2
    let t := γ*d^2
    let u := γ*d*e
    γ*s*t+A*t^2+B*t*u+C*u^2=0 := by dsimp; ring

theorem minor_identity {R : Type*} [CommRing R] (a b c x y z : R) :
    b*c*(c*y-b*z)^2 =
    (b*y^2+c*z^2)*(a^3+b^3+c^3) +
    (a^2*x-b^2*y-c^2*z)*(a^2*x+b^2*y+c^2*z) -
    a^3*(a*x^2+b*y^2+c*z^2) := by ring

private theorem minor_vanishes {R : Type*} [CommRing R] {a b c x y z : R}
    (hb : IsUnit b) (hc : IsUnit c) (f : a^3+b^3+c^3=0)
    (t : a^2*x+b^2*y+c^2*z=0) (q : a*x^2+b*y^2+c*z^2=0) :
    (c*y-b*z)^2=0 := by
  have m := minor_identity a b c x y z
  rw [f,t,q] at m
  obtain ⟨i,hi⟩ := (hb.mul hc).exists_left_inv
  linear_combination i*m-(c*y-b*z)^2*hi

/-- This is valid also modulo a prime power. A prime-power divisor of the candidate
    tangent cofactor, at which all three directions are units, must divide the target. -/
theorem source_vanishes {R : Type*} [CommRing R] {a b c x y z : R}
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (f : a^3+b^3+c^3=0)
    (t : a^2*x+b^2*y+c^2*z=0) (q : a*x^2+b*y^2+c*z^2=0) :
    x^3+y^3+z^3=0 := by
  have m₁ : (a*y-b*x)^2=0 := minor_vanishes (a := c) (x := z) hb ha
    (by linear_combination f) (by linear_combination t) (by linear_combination q)
  have m₂ : (a*z-c*x)^2=0 := minor_vanishes (a := b) (x := y) hc ha
    (by linear_combination f) (by linear_combination t) (by linear_combination q)
  obtain ⟨i,hi⟩ := (ha.pow 3).exists_left_inv
  have h : a^3*(x^3+y^3+z^3)=0 := by
    linear_combination -2*x^3*f+3*a*x^2*t+(a*y+2*x*b)*m₁+(a*z+2*x*c)*m₂
  linear_combination i*h-(x^3+y^3+z^3)*hi

/-- A prime dividing the cubic norm of a direction and one of its coordinates belongs
    to the precomputable exceptional list of an auxiliary tangent lattice. -/
theorem exceptional_prime {K : Type*} [Field K] {b c Y Z : K}
    (hz : Z≠0) (t : b^2*Y+c^2*Z=0) (f : Y^3+Z^3=0) : b^6=c^6 := by
  have poweq := congrArg (fun w : K => w^3)
    (show b^2*Y = -(c^2*Z) by linear_combination t)
  apply mul_right_cancel₀ (pow_ne_zero 3 hz)
  linear_combination b^6*f-poweq

/-- The nonsingular binary cubic governing the last flex case at a prime dividing n. -/
theorem flex_residue {R : Type*} [CommRing R] {β : R} (h : β^3= -1) (X y : R) :
    X^3-3*β^4*y^2*X-2*y^3=(X+β^2*y)^2*(X-2*β^2*y) := by
  linear_combination 2*(β^3-1)*y^3*h

theorem flex_expansion {R : Type*} [CommRing R] {p B n : R}
    (hb : B^3= -1+p^3*(n-1)) (X y k : R) :
    (p*X)^3+y^3+(-B^2*y+p^3*k)^3 =
    p^3*(X^3+(2*(n-1)-p^3*(n-1)^2)*y^3+
      3*B^4*y^2*k-3*p^3*B^2*y*k^2+p^6*k^3) := by
  linear_combination -(B^3-1+p^3*(n-1))*y^3*hb

theorem squarefree_transfer {R : Type*} [CommRing R]
    (a b c x y z s q : R)
    (conic : a*(s*a+q*x)^2+b*(s*b+q*y)^2+c*(s*c+q*z)^2=0) :
    2*((s*a+q*x)^3+(s*b+q*y)^3+(s*c+q*z)^3)+s^3*(a^3+b^3+c^3) =
    q^2*(3*s*(a*x^2+b*y^2+c*z^2)+2*q*(x^3+y^3+z^3)) := by
  linear_combination 3*s*conic

#print axioms squarefree_transfer
#print axioms flex_residue
#print axioms flex_expansion
#print axioms parameterization
#print axioms minor_identity
#print axioms source_vanishes
#print axioms exceptional_prime
end ThreeCubesResearch.OrdinaryTangentConic
