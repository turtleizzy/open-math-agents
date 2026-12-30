import Dec29FXFixedOneChart
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Local section at the ramified prime in the fixed-sign theorem. -/
namespace ThreeCubesResearch.FX.FixedOne
section
variable {R : Type*} [CommRing R]

theorem wild_point {d s x y : R}
    (hs : (3+9*d^2)*s = d^2-1)
    (hx : 2*x = 1-3*s) (hy : 2*y = 1+3*s) :
    2*(x+y) = 2 ∧ 4*q x y = 1+27*s^2 ∧
    4*x = (1-9*s)*(1+d^2) ∧ 4*y = (1-9*s)*(2*d^2) := by
  unfold q
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination hx+hy
  · rw [show 4*(x^2-x*y+y^2) = (2*x)^2-(2*x)*(2*y)+(2*y)^2 by ring,
        hx,hy]
    ring
  · linear_combination 2*hx+hs
  · linear_combination 2*hy+2*hs

theorem wild_norm {j : R} (hj : j^2 = -3) (d : R) :
    norm3 (3*d) 3 0 (-j) = 3^3*(1+j*d^2) := by
  unfold norm3
  linear_combination -9*d^2*j*hj

theorem scalar_units (d r : R) : norm3 (3*d) 1 r 0 = 1+3*d*r^3 := by
  unfold norm3
  ring

theorem unit_cubes (t : R) :
    (1+3*t)^3 = 1+9*(t+3*t^2+3*t^3) := by ring

theorem local_curve (x z : R) :
    4*(z^3+q x (1-x))-1 = 4*z^3+3*(2*x-1)^2 := by
  unfold q
  ring

theorem special (x : R) (hx : 2*x = 7) :
    4*((-3)^3+q x (1-x))=1 := by
  have m := local_curve x (-3)
  rw [hx] at m
  linear_combination m

theorem sign (n : R) (z x y : R) (hn : n = z^3+q x y) :
    -n = (-z)^3 + (-1)*q (-x) (-y) := by
  unfold q at *
  linear_combination -hn
end

theorem wild_class (s c : ZMod 9) (hc : 4*c = 1+27*s^2) :
    6 - c = -1 := by
  have h : (27 : ZMod 9) = 0 := by decide
  rw [h,zero_mul,add_zero] at hc
  have h' : ∀ c : ZMod 9, 4*c = 1 → 6-c = -1 := by decide
  exact h' c hc

theorem residues (n : ZMod 9) (h4 : n ≠ 4) (h5 : n ≠ 5) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 6 ∨
    -n = 1 ∨ -n = 2 ∨ -n = 6 := by
  have h : ∀ n : ZMod 9, n ≠ 4 → n ≠ 5 →
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 6 ∨
      -n = 1 ∨ -n = 2 ∨ -n = 6 := by decide
  exact h n h4 h5

#print axioms wild_point
#print axioms wild_norm
#print axioms scalar_units
#print axioms unit_cubes
#print axioms local_curve
#print axioms special
#print axioms sign
#print axioms wild_class
#print axioms residues
end ThreeCubesResearch.FX.FixedOne
