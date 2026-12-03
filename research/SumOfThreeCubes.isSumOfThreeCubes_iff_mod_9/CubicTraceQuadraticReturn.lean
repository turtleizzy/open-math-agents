module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ThreeCubesResearch.CubicTraceQuadraticReturn

/-- The two imaginary coordinates from the cubic trace after tripling. -/
public theorem finite_point {K : Type*} [CommRing K] (d w : K) (hw : w^2+6=0) :
    let den := 6*(d^2+24)
    let X := 6*(d^3+9*d^2+24*d+24)
    let U := d^3-72*d
    let Y := X-12*d*(d^2+12*d+24)
    (X+w*U)^3+(X-w*U)^3+Y^3=3*(1+d)*den^3 := by
  dsimp
  linear_combination 6*(6*(d^3+9*d^2+24*d+24))*(d^3-72*d)^2*hw

/-- The normalized point at infinity is on Fermat for both choices of c. -/
public theorem boundary {K : Type*} [CommRing K] (w c m : K)
    (hw : w^2+6=0) (hm : m+(1-2*m^3)*c^2=0) :
    (1+w*m*c)^3+(-w*c)^3+(-1+w*m*c)^3=0 := by
  linear_combination w*c^3*(2*m^3-1)*hw+6*w*c*hm

/-- First-order secant at the Fermat direction, in the quotient by D².
The small imaginary corrections on the first and third direction entries
already vanish in this quotient. All quantities here are cleared of 2. -/
public theorem first_order {K : Type*} [CommRing K] (D x w U C V : K)
    (h : D^2=0) :
    let q1 := x+w*D*U
    let q2 := x-w*D*U
    let q3 := x+D*V
    let v2 := -w*D*C
    let H := q1+q2*v2^2+q3
    let J := q1^2+q2^2*v2-q3^2
    let s2 := D*(2*V+w*(x*C-2*U))
    2*J+s2*H=0 ∧
      2*q1+s2=2*x+2*D*V+w*D*x*C ∧
      2*q2+s2*v2=2*x-2*w*D*U ∧
      2*q3-s2=2*x+w*D*(2*U-x*C) := by
  have h3 : D^3=0 := by rw [pow_succ,h,zero_mul]
  have h4 : D^4=0 := by rw [pow_succ,h3,zero_mul]
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> simp [h,h3,h4]

/-- Cubes of three units in a single nonzero residue class modulo three
have sum of valuation exactly one. This identity operates over any ring. -/
public theorem equal_unit_cubes {K : Type*} [CommRing K] (e a b c : K) :
    (e+3*a)^3+(e+3*b)^3+(e+3*c)^3 =
    3*(e^3+3*(e^2*(a+b+c)+3*e*(a^2+b^2+c^2)+3*(a^3+b^3+c^3))) := by ring

/-- The ordinary third point when the quadratic pair has parameters ±sqrt(t).
The two assumptions are the even and odd coefficients in its level equation. -/
public theorem conjugate_chord {K : Type*} [CommRing K] (n t a b c u v w : K)
    (evenPart : a^3+b^3+c^3+3*t*(a*u^2+b*v^2+c*w^2)=n)
    (oddPart : 3*(a^2*u+b^2*v+c^2*w)+t*(u^3+v^3+w^3)=0) :
    let D := u^3+v^3+w^3
    let C := 3*(a*u^2+b*v^2+c*w^2)
    (D*a-C*u)^3+(D*b-C*v)^3+(D*c-C*w)^3=n*D^3 := by
  dsimp
  linear_combination (u^3+v^3+w^3)^3*evenPart -
    (u^3+v^3+w^3)^2*(3*(a*u^2+b*v^2+c*w^2))*oddPart

/-- The smaller example of the concrete quadratic-return program, k=2. -/
public theorem sample :
    let D : ℤ := 819068281119951485504914775895627598576024
    let x : ℤ := -117309580210159043656380517871423163200632
    let y : ℤ := 1849555088701485624606082208825875228402583
    let z : ℤ := -1446802240866127370991178602194413691276695
    x^3+y^3+z^3=6*D^3 ∧ D%3≠0 ∧ Nat.gcd D.natAbs
      (Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs))=1 := by decide +kernel

/-- Small good or bad fibers have a smooth affine residue. -/
public def smoothResidues (p : ℕ) [NeZero p] : Prop :=
  ∀ k : ZMod p, ∃ x y : ZMod p, let z := k+2-x-y
    x^3+y^3+z^3=3*k ∧ (x^2≠z^2 ∨ y^2≠z^2)

public theorem small_places : smoothResidues 5 ∧ smoothResidues 7 := by
  unfold smoothResidues
  decide +kernel

#print axioms small_places
#print axioms finite_point
#print axioms boundary
#print axioms first_order
#print axioms equal_unit_cubes
#print axioms conjugate_chord
#print axioms sample
end ThreeCubesResearch.CubicTraceQuadraticReturn
