import SemiprimeChartCycleDefect
import Mathlib.Algebra.Polynomial.Derivative

/-! A simple root shared by one factor of each product cannot persist
in the quotient at a good prime, when the two parameters have different
lifts modulo its square. -/
namespace ThreeCubesResearch.SemiprimeChartCycleLifts
open Polynomial

private theorem minor_dvd {p b d s t u v : ℤ} (hp : Prime p) (hv : ¬ p ∣ v)
    (h₁ : p ∣ s*u-t*v) (h₂ : p ∣ b*u-d*v) : p ∣ d*s-b*t := by
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  have h : p ∣ v*(d*s-b*t) := ⟨b*j-s*k, by linear_combination b*hj-s*hk⟩
  exact (hp.dvd_mul.mp h).resolve_left hv

theorem quotient_unit {p a b c d z : ℤ} (hp : Prime p) (F J U V : ℤ[X])
    (hprod : (C b * X - C a) * U - (C d * X - C c) * V = F*J)
    (hroot : p^2 ∣ F.eval z)
    (hu : p ∣ b*z-a) (hv : p ∣ d*z-c)
    (hsimple : ¬ p ∣ V.eval z) (hdet : ¬ p^2 ∣ b*c - d*a) :
    ¬ p ∣ J.eval z := by
  rintro ⟨j, hj⟩
  obtain ⟨f, hf⟩ := hroot
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  have he := congrArg (fun P : ℤ[X] => P.eval z) hprod
  simp only [eval_sub, eval_mul, eval_C, eval_X] at he
  rw [hs, ht, hf] at he
  have h₁ : p ∣ s*U.eval z-t*V.eval z := by
    refine ⟨f*J.eval z, mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination he
  have hd := congrArg (fun P : ℤ[X] => (derivative P).eval z) hprod
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul,
    mul_one, zero_add, sub_zero, eval_sub, eval_add, eval_mul, eval_C,
    eval_X] at hd
  rw [hs, ht, hf, hj] at hd
  have h₂ : p ∣ b*U.eval z-d*V.eval z := by
    refine ⟨(derivative F).eval z*j+p*f*(derivative J).eval z
      -s*(derivative U).eval z+t*(derivative V).eval z, ?_⟩
    linear_combination hd
  obtain ⟨k, hk⟩ := minor_dvd hp hsimple h₁ h₂
  exact hdet ⟨k, by linear_combination d*hs-b*ht+p*hk⟩

#print axioms quotient_unit
end ThreeCubesResearch.SemiprimeChartCycleLifts
