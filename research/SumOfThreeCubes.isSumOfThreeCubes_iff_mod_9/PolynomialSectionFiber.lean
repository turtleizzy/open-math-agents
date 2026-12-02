module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A rational fiber obstruction for any polynomial representation of the
indeterminate by three cubes. The input concerning two rational cubes is
Huguin's Lemma B.1, kept as an explicit hypothesis. -/

namespace ThreeCubesResearch.PolynomialSectionFiber

open Polynomial

public abbrev FourObstruction := ∀ u v w : ℚ, u^3+v^3=4*w^3 → w=0

public theorem fiber_identity (x y z : ℚ) :
    (x-3*y)^3+(y-3*x)^3-32*z^3=2*(3*(x+y)^3-16*(x^3+y^3+z^3)) := by ring

public theorem obstructed_fiber (H : FourObstruction) {x y z t : ℚ}
    (h : x^3+y^3+z^3=t) (ht : t≠0) : 3*(x+y)^3≠16*t := by
  intro he
  have four : (x-3*y)^3+(y-3*x)^3=4*(2*z)^3 := by
    linear_combination fiber_identity x y z+2*he-32*h
  have hz := H _ _ _ four
  have hs : x+y≠0 := by intro bad; apply ht; rw [bad] at he; linarith
  have zero : (x+y)*((x+y)^2+12*(x-y)^2)=0 := by
    have e : z=0 := by linarith
    rw [e] at h
    linear_combination -he+16*h
  have hpos := sq_pos_of_ne_zero hs
  have h2 := sq_nonneg (x-y)
  nlinarith [((mul_eq_zero.mp zero).resolve_left hs)]

public theorem slope {f g h : ℚ[X]} {a : ℚ} (hs : f^3+g^3+h^3=X)
    (hf : f.eval 0=a) (hg : g.eval 0= -a) (hh : h.eval 0=0) :
    3*a^2*(derivative (f+g)).eval 0=1 := by
  have e := congrArg (fun p : ℚ[X] => (derivative p).eval 0) hs
  simp [derivative_pow,hf,hg,hh] at e
  simp only [map_add,eval_add]
  linear_combination e

private theorem eval_section {f g h : ℚ[X]} (hs : f^3+g^3+h^3=X) (r : ℚ) :
    (f.eval r)^3+(g.eval r)^3+(h.eval r)^3=r := by
  simpa using congrArg (eval r) hs

/-- A pair sum vanishing linearly at zero precludes a section when the
remaining coordinate also vanishes there. -/
public theorem no_linear_sum (H : FourObstruction) {f g h : ℚ[X]} {a k : ℚ}
    (hs : f^3+g^3+h^3=X) (hf : f.eval 0=a) (hg : g.eval 0= -a) (hh : h.eval 0=0)
    (sum : f+g=C k*X) : False := by
  have e := slope hs hf hg hh
  rw [sum] at e
  simp at e
  have ha : a≠0 := by intro hz; simp [hz] at e
  let t := 12*a^3
  have ht : t≠0 := mul_ne_zero (by decide) (pow_ne_zero _ ha)
  have sd := congrArg (eval t) sum
  simp only [eval_add,eval_mul,eval_C,eval_X] at sd
  have v : f.eval t+g.eval t=4*a := by dsimp [t] at sd; linear_combination sd+4*a*e
  apply obstructed_fiber H (eval_section hs t) ht
  rw [v]; dsimp [t]; ring

public theorem quadratic_root {f g h : ℚ[X]} {b c : ℚ} (hs : f^3+g^3+h^3=X)
    (sum : f+g=C b*X+C c*X^2) (hc : c≠0) :
    (h.eval (-b/c))^3 = -b/c := by
  let t := -b/c
  have sd := congrArg (eval t) sum
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at sd
  have h0 : f.eval t= -g.eval t := by
    apply eq_neg_of_add_eq_zero_left
    rw [sd]; dsimp [t]; field_simp; ring
  have e := eval_section hs t
  rw [h0] at e
  change h.eval t^3=t
  linear_combination e

end ThreeCubesResearch.PolynomialSectionFiber
