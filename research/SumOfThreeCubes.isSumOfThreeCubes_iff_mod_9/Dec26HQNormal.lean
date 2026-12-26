import Dec26HQCoeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Normalize the nonzero cubic coefficient e by writing the linear
coefficient of the depressed quartic as 2 B e. -/
namespace ThreeCubesResearch.QuarticTrace

structure Normal (a B c e l j m : ℚ) : Prop where
  four : 8*e*l=12*a*e^2+c^2-B^2*(4*a*e^2+c^2)
  three : 6*e*j= -B^3*e^3+6*B*a*c*e-3*B*c*l+9*B*e^3
  two : 4*B^2*a^2*e^2-5*B^2*c*e^2+2*B*c*j-6*a^2*e^2-a*c^2-3*c*e^2+2*l^2=0
  one : -3*B^3*a*e^3+B*a^2*c*e+3*B*a*e^3+2*B*c^2*e-2*j*l=0
  zero : 9*B^4*e^4+12*B^2*a^3*e^2+18*B^2*a*c*e^2-18*B^2*e^4-
    12*a^3*e^2-3*a^2*c^2-18*a*c*e^2-4*c^3+9*e^4+12*j^2-4*m=0

theorem normalize {a b c d e f l j m : ℚ} (h : Coeff a b c d e f l j m) (he : e≠0) :
    ∃ B, f=B*c/2 ∧ Normal a B c e l j m := by
  let B := b/(2*e)
  have hb : b=2*B*e := by unfold B; field_simp
  have hd : d= -3*e^2/2 := by linear_combination -h.six/2
  have hf : f=B*c/2 := by
    apply mul_left_cancel₀ he
    linear_combination -h.five/4+c*hb/4
  refine ⟨B,hf,?_⟩
  rw [hb,hd,hf] at h
  constructor
  · linear_combination h.four
  · linear_combination -h.three/8
  · linear_combination h.two/4
  · linear_combination h.one/8
  · linear_combination h.zero/16

#print axioms normalize
end ThreeCubesResearch.QuarticTrace
