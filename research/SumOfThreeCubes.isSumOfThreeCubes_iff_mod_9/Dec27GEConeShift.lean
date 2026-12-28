import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic

/-! The arithmetic support of the shifted matrix cone transform. -/

namespace ThreeCubesResearch.Dec27GE.Cone

variable {R : Type*} [CommRing R]

def dual (q d t : R) := 27*(q^3+t^3*d)+t^6
def shifted (q b t : R) := 3*q+3*t*b+t^2

theorem dual_eval (q d b t : R) (h : shifted q b t=0) :
    dual q d t = -27*t^3*(b^3-q*b-d) := by
  unfold dual
  unfold shifted at h
  linear_combination (9*b^2*t^2-9*b*q*t-3*b*t^3+9*q^2-3*q*t^2+t^4)*h

theorem dual_char {K : Type*} [Field K] (h3 : (3:K) ≠ 0)
    (q d b t : K) (ht : t ≠ 0) (h : shifted q b t=0) :
    dual q d t=0 ↔ b^3-q*b-d=0 := by
  have h27 : (27:K) ≠ 0 := by rw [show (27:K)=3^3 by ring]; exact pow_ne_zero 3 h3
  rw [dual_eval _ _ _ _ h, mul_eq_zero, or_iff_right (mul_ne_zero (neg_ne_zero.mpr h27)
    (pow_ne_zero 3 ht))]

theorem simple_root {K : Type*} [Field K] (hn : ¬IsSquare (-(3:K)))
    (q b t : K) (ht : t ≠ 0) (h : shifted q b t=0) :
    3*b^2-q ≠ 0 := by
  intro hs
  apply hn
  refine ⟨(6*b+t)/t, ?_⟩
  unfold shifted at h
  field_simp
  linear_combination -4*h - 12*hs

theorem integral_exclusion (q d t : ℤ) (ht : ¬3∣t) : dual q d t ≠ 0 := by
  intro e
  have z := congrArg (fun x : ℤ => (x:ZMod 3)) e
  unfold dual at z
  push_cast at z
  have h : (27:ZMod 3)=0 := by decide
  rw [h,zero_mul,zero_add] at z
  exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    ((show ∀ u : ZMod 3, u^6=0 → u=0 by decide) _ z))

end ThreeCubesResearch.Dec27GE.Cone

#print axioms ThreeCubesResearch.Dec27GE.Cone.dual_char
#print axioms ThreeCubesResearch.Dec27GE.Cone.simple_root
#print axioms ThreeCubesResearch.Dec27GE.Cone.integral_exclusion
