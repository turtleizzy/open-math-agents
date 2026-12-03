module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Algebra for ramified small primes on a saturated radial plane. -/
namespace ThreeCubesResearch.RadialRamifiedDescent

/-- Write x,y as K h ± s where J=2K. This change is integral
at the primes used in the local argument. -/
public theorem centered {R : Type*} [CommRing R] (I K h s : R) :
    (K*h+s)^3+(K*h-s)^3+(I*h)^3 =
      (I^3+2*K^3)*h^3+6*K*h*s^2 := by ring

/-- The factor controlling the distance to the local two-torsion point. -/
public theorem near_torsion {R : Type*} [CommRing R] (C r h J s : R)
    (hval : C*r^3=C*h^3+3*J*h*s^2) :
    C*(r-h)*(r^2+r*h+h^2)=3*J*h*s^2 := by
  linear_combination hval

/-- Cleared abscissa in translation by (e,0) on y²=x³−e³. -/
public theorem translate {R : Type*} [CommRing R] (x y e : R)
    (hval : y^2=x^3-e^3) :
    y^2-(x+2*e)*(x-e)^2=3*e^2*(x-e) := by
  linear_combination hval

/-- If 3 divides J and h, the full original triple has level divisible by 27. -/
public theorem level_at_three {R : Type*} [CommRing R] (I u b x : R) :
    x^3+(9*u*b-x)^3+(3*I*b)^3 =
      27*(u*b*x^2-9*u^2*b^2*x+27*u^3*b^3+I^3*b^3) := by ring

/-- For J=2K, h=2b the level modulo 8 is the stated single monomial. -/
public theorem level_at_two (C K b s : ZMod 8) :
    C*(2*b)^3+3*(2*K)*(2*b)*s^2=4*K*b*s^2 := by
  calc
    _ = (8:ZMod 8)*(C*b^3+K*b*s^2)+4*K*b*s^2 := by ring
    _ = _ := by rw [show (8:ZMod 8)=0 by decide, zero_mul, zero_add]

public theorem dyadic_exception (K b s : ZMod 8) :
    4*K*b*s^2≠0 ↔ 4*K=4 ∧ 4*b=4 ∧ 4*s=4 := by
  revert K b s
  decide

/-- Dividing the cube map by 9 on the principal units gives a simple
root lifting problem over the 3-adic integers. -/
public theorem cube_principal_three {R : Type*} [CommRing R] (t : R) :
    (1+3*t)^3=1+9*(t+3*t^2+3*t^3) := by ring

public theorem cubic_unit_two (u : ZMod 2) : u^2+u+1 ≠ 0 := by
  revert u
  decide

public theorem cubic_unit_three {R : Type*} [CommRing R] (a : R) :
    (1+3*a)^2+(1+3*a)+1=3*(1+3*a+3*a^2) := by ring

public theorem unit_discriminant_nine (I J : ZMod 9) (hJ : J^3≠0) :
    J^3+4*I^3≠0 := by
  revert I J
  decide

/-- A nonunit h in a cubefree integral point at a small prime
dividing J forces the unique dyadic valuation pattern. -/
public theorem nonunit_height (j b w a c : ℤ)
    (hj : 1≤j) (hb : 1≤b) (hw : 0≤w) (hc : 0≤c) (hcube : a<3)
    (hsum : min (3*b) (c+j+b+2*w) ≤ a) :
    c=0 ∧ j=1 ∧ b=1 ∧ w=0 ∧ a=2 := by
  omega

/-- The threshold in the translated integral locus is even and at most zero.
At 2 the bound vanishes exactly at j=1. -/
public theorem dyadic_threshold (j : ℤ) (hj : 1≤j) :
    j%2-j = -2*(j/2) ∧ (j%2-j=0 ↔ j=1) := by omega

/-- At 3 the bound vanishes exactly at j=1,2. -/
public theorem triadic_threshold (j : ℤ) (hj : 1≤j) :
    (1+j)%2+1-j = -2*((j-1)/2) ∧ ((1+j)%2+1-j=0 ↔ j=1 ∨ j=2) := by omega

/-- If two coprime multiples have the same class T of order dividing
two modulo a subgroup, their common generator has that same class. -/
public theorem coprime_two_class {G : Type*} [AddCommGroup G]
    (P T : G) (m k : ℤ) (hcop : m.gcd k=1) (hT : (2:ℤ) • T=0)
    (hm : m • P=T) (hk : k • P=T) : P=T := by
  have hbez : m.gcdA k*m + m.gcdB k*k=1 := by
    rw [mul_comm (m.gcdA k), mul_comm (m.gcdB k), ← Int.gcd_eq_gcd_ab, hcop]
    rfl
  have hP : P = (m.gcdA k+m.gcdB k) • T := by
    calc P= (m.gcdA k*m + m.gcdB k*k) • P := by rw [hbez, one_smul]
         _= (m.gcdA k+m.gcdB k) • T := by rw [add_smul, ←smul_smul, ←smul_smul, hm, hk, add_smul]
  generalize ha : m.gcdA k+m.gcdB k = a at hP
  by_cases h : a%2=0
  · have he : a=a/2*2 := by omega
    rw [he, ←smul_smul, hT, smul_zero] at hP
    rw [hP, smul_zero] at hm
    exact hP.trans hm
  · have ho : a=a/2*2+1 := by omega
    rw [ho, add_smul, ←smul_smul, hT, smul_zero, zero_add, one_smul] at hP
    exact hP

end ThreeCubesResearch.RadialRamifiedDescent

#print axioms ThreeCubesResearch.RadialRamifiedDescent.centered
#print axioms ThreeCubesResearch.RadialRamifiedDescent.near_torsion
#print axioms ThreeCubesResearch.RadialRamifiedDescent.translate
#print axioms ThreeCubesResearch.RadialRamifiedDescent.level_at_three
#print axioms ThreeCubesResearch.RadialRamifiedDescent.level_at_two
#print axioms ThreeCubesResearch.RadialRamifiedDescent.dyadic_exception
#print axioms ThreeCubesResearch.RadialRamifiedDescent.cube_principal_three
#print axioms ThreeCubesResearch.RadialRamifiedDescent.cubic_unit_two
#print axioms ThreeCubesResearch.RadialRamifiedDescent.cubic_unit_three
#print axioms ThreeCubesResearch.RadialRamifiedDescent.unit_discriminant_nine
#print axioms ThreeCubesResearch.RadialRamifiedDescent.nonunit_height
#print axioms ThreeCubesResearch.RadialRamifiedDescent.dyadic_threshold
#print axioms ThreeCubesResearch.RadialRamifiedDescent.triadic_threshold
#print axioms ThreeCubesResearch.RadialRamifiedDescent.coprime_two_class
