import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Three moving offsets. The unbounded denominator specialization uses
a separate elliptic curve argument. -/
namespace ThreeCubesResearch.GEJet

structure Jet (n X Y Z A B C D : ℚ) : Prop where
  base : A^3+B^3+C^3=n
  constant : X^3+Y^3+Z^3=n*(1-D)
  linear : 3*(X^2*A+Y^2*B+Z^2*C)=n*(1-D)
  quadratic : 3*(X*A^2+Y*B^2+Z*C^2)=n*(1-D)

variable {n X Y Z A B C D t u v : ℚ}

theorem Jet.identity (h : Jet n X Y Z A B C D) :
    (X+D*A)^3+(Y+D*B)^3+(Z+D*C)^3=n := by
  linear_combination h.constant + D*h.linear + D^2*h.quadratic + D^3*h.base

theorem Jet.scale (h : Jet n X Y Z A B C D) (k : ℚ) :
    Jet (k^3*n) (k*X) (k*Y) (k*Z) (k*A) (k*B) (k*C) D := by
  constructor
  · linear_combination k^3*h.base
  · linear_combination k^3*h.constant
  · linear_combination k^3*h.linear
  · linear_combination k^3*h.quadratic

theorem Jet.mixed (h : Jet n X Y Z A B C D) :
    let x := X+D*A
    let y := Y+D*B
    let z := Z+D*C
    3*(x*A^2+y*B^2+z*C^2)=n*(2*D+1) ∧
    3*(x^2*A+y^2*B+z^2*C)=n*(D^2+D+1) := by
  dsimp
  constructor
  · linear_combination h.quadratic + 3*D*h.base
  · linear_combination h.linear + 2*D*h.quadratic + 3*D^2*h.base

theorem moments (hv : v^2=(t^3+2)*(4-t*u^2)) :
    let r := (-t^2*u+v)/2
    let s := (-t^2*u-v)/2
    r+s+t^2*u=0 ∧ r^2+s^2+t*u^2=2*(t^3+2) ∧
    2*(r^3+s^3+u^3)=(t^3+2)*((t^3+1)*u^3-6*t^2*u) := by
  dsimp
  refine ⟨by ring,?_,?_⟩
  · linear_combination hv/2
  · linear_combination -3*t^2*u*hv/2

theorem elliptic (hv : v^2=(t^3+2)*(4-t*u^2))
    (hn : 54*n=(t^3+2)*((t^3+1)*u^3-6*t^2*u+14))
    (hd : D*((t^3+1)*u^3-6*t^2*u+14)=(t^3+1)*u^3-6*t^2*u-40) :
    Jet n 1 1 t ((2-t^2*u+v)/6) ((2-t^2*u-v)/6) ((t+u)/3) D := by
  obtain ⟨a,b,c⟩ := moments hv
  have k : 1^3+1^3+t^3=n*(1-D) := by
    linear_combination (D-1)*hn/54 + (t^3+2)*hd/54
  refine ⟨?_,k,?_,?_⟩
  · linear_combination (6*a + 6*b + c - hn)/54
  · linear_combination k+a
  · linear_combination k+(2*a+b)/3

theorem quartic {w r q x y : ℚ} (hw : w≠0) (hq : q=4*w^2) (hx : (q-t)*x=2)
    (hy : 2*y=r*x^2) (hr : r^2=(t^3+2)*(q-t)) :
    2*y^2=(q^3+2)*x^3-6*q^2*x^2+12*q*x-8 ∧
    (r/w)^2=(t^3+2)*(4-t*(1/w)^2) := by
  constructor
  · rw [show y=r*x^2/2 by linear_combination hy/2,div_pow,mul_pow,hr]
    have ex : t*x=q*x-2 := by linear_combination -hx
    calc
      _ = (t^3+2)*x^3 := by linear_combination (t^3+2)*x^3*hx/2
      _ = _ := by rw [show (t^3+2)*x^3=(t*x)^3+2*x^3 by ring,ex];ring
  · field_simp
    rw [hr,hq]
    ring

#print axioms Jet.identity
#print axioms Jet.scale
#print axioms Jet.mixed
#print axioms elliptic
#print axioms quartic
end ThreeCubesResearch.GEJet
