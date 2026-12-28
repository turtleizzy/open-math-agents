import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.BinaryContact

/-- All four coefficients are rational. The pair sum is allowed to vanish. -/
structure Contact (a b c e : ℚ) : Prop where
  first : 3*(a^2*b+c^2*e)=a^3+c^3
  second : 3*(a*b^2+c*e^2)=a^3+c^3
  regular : a^3+c^3 ≠ 0

variable {a b c e : ℚ}

theorem Contact.square (h : Contact a b c e) :
    9*a*c*(a*e-c*b)^2=2*(a^3+c^3)^2 := by
  linear_combination 3*(a^3+c^3)*h.second - (3*(a^2*b+c^2*e)+(a^3+c^3))*h.first

theorem Contact.slope (h : Contact a b c e) :
    ∃ r : ℚ, r ≠ 0 ∧ c = 2*r^2*a ∧ 3*b = (1+4*r^3)*a ∧ 3*r*e = (2*r^3-1)*a := by
  let s := a^3+c^3
  let E := a*e-c*b
  have nz : s ≠ 0 := h.regular
  have sq : 9*a*c*E^2 = 2*s^2 := h.square
  have ne : 9*a*c*E^2 ≠ 0 := sq.symm ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 nz)
  have na : a ≠ 0 := fun z => ne (by simp [z])
  have nE : E ≠ 0 := fun z => ne (by simp [z])
  let r := -s/(3*a*E)
  have nr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr nz) (mul_ne_zero (mul_ne_zero (by norm_num) na) nE)
  have rr : 3*a*r*E = -s := by unfold r;field_simp
  have u : c = 2*r^2*a := by
    apply mul_left_cancel₀ (show (9:ℚ)*a*E^2 ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero 2 nE))
    linear_combination sq - 2*(3*a*r*E-s)*rr
  have f : 3*b*s = a*s-3*c^2*E := by
    unfold s E
    linear_combination a*h.first
  have g : 3*e*s = c*s+3*a^2*E := by
    unfold s E
    linear_combination c*h.first
  refine ⟨r,nr,u,?_,?_⟩
  · apply mul_right_cancel₀ nz
    rw [f,u]
    linear_combination -4*r^3*a*rr
  apply mul_right_cancel₀ nz
  linear_combination r*g+r*s*u+a*rr

#print axioms Contact.slope

end ThreeCubesResearch.BinaryContact
