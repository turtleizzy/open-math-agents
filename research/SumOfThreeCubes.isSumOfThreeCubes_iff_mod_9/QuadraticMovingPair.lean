import Mathlib.Tactic

/-! Arithmetic for the genus-four halving obstruction attached to a moving
quadratic pair sum. -/
namespace ThreeCubesResearch.QuadraticMovingPair

theorem derivative_condition {a b c x' y' z' : ℚ} (hc : c=0) (hb : b = -a)
    (h : 3*a^2*x'+3*b^2*y'+3*c^2*z'=1) : 3*a^2*(x'+y')=1 := by
  rw [hc,hb] at h
  linear_combination h

theorem normalized_equation {q t x y z : ℚ} (hs : x+y=q^2*t*(1-t)/3)
    (hn : x^3+y^3+z^3=t) :
    t-q^6*t^3*(1-t)^3/108-z^3=q^2*t*(1-t)*(x-y)^2/4 := by
  rw [←show (x+y)^3/4=q^6*t^3*(1-t)^3/108 by rw [hs]; ring]
  rw [show q^2*t*(1-t)=3*(x+y) by rw [hs]; ring]
  linear_combination -hn

theorem repeated_root_condition {q t : ℚ}
    (h : q^6*t^2*(1-t)^3=108)
    (h' : q^6*t*(1-t)^2*(2-5*t)=0) : q^6=3125 := by
  rcases mul_eq_zero.mp h' with a|b
  · rcases mul_eq_zero.mp a with a|b
    · rcases mul_eq_zero.mp a with a|b
      · rw [a] at h; norm_num at h
      · rw [b] at h; norm_num at h
    · have t0 : 1-t=0 := pow_eq_zero_iff (by decide) |>.mp b
      rw [t0] at h; norm_num at h
  · have tt : t=2/5 := by linarith
    rw [tt] at h
    linear_combination (3125/108)*h

theorem residue_identity {R : Type*} [CommRing R] [CharP R 11] (t : R) :
    (3+10*t+6*t^2)^3-t+4*t^3*(1-t)^3 =
      3^3*(1+6*t+9*t^2+7*t^3)^2 := by
  have h : (11:R)=0 := CharP.cast_eq_zero R 11
  linear_combination (-101*t^6-210*t^5-213*t^4-110*t^3-36*t^2-5*t)*h

theorem residue_test :
    (3:ZMod 11)^6=3 ∧ (108:ZMod 11)*4=3 ∧
    ((1:ZMod 11)-(3+10+6))=6*(-3) ∧ (∀ y : ZMod 11, y^2≠6) := by
  decide +kernel

#print axioms derivative_condition
#print axioms normalized_equation
#print axioms repeated_root_condition
#print axioms residue_identity
#print axioms residue_test
end ThreeCubesResearch.QuadraticMovingPair
