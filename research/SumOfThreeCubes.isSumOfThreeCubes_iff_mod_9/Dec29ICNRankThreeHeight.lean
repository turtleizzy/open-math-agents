import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Height comparison for a triangle of points summing to zero. -/

namespace ThreeCubesResearch.ICN.Line.RankThree

theorem compare_heights {a b d H : ℝ}
    (ha : |b+d-2*a| ≤ H) (hb : |a+d-2*b| ≤ H) :
    3*|a-b| ≤ 2*H := by
  rw [abs_le] at ha hb
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

theorem height_det {p q r H x y : ℝ}
    (hp : H ≤ p ∧ 4*p ≤ 5*H) (hq : H ≤ q ∧ 4*q ≤ 5*H)
    (hr : H ≤ r ∧ 4*r ≤ 5*H) :
    H*(x^2+y^2) ≤ 4*(p*x^2 + (r-p-q)*x*y + q*y^2) := by
  have hH : 0 ≤ H := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hp.1 (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hq.1 (sq_nonneg y)
  rcases le_total 0 (x*y) with h|h
  · have h₃ := mul_le_mul_of_nonneg_right
      (show -6*H ≤ 4*(r-p-q) by linarith) h
    linarith only [h₁,h₂,h₃,mul_nonneg hH (sq_nonneg (x-y))]
  · have h₃ := mul_le_mul_of_nonpos_right
      (show 4*(r-p-q) ≤ 6*H by linarith) h
    linarith only [h₁,h₂,h₃,mul_nonneg hH (sq_nonneg (x+y))]

variable {G : Type*} [AddCommGroup G]

theorem height_independent {P Q : G} {h : G → ℝ} {H : ℝ}
    (hH : 0 < H) (hz : h 0 = 0)
    (hp : H ≤ h P ∧ 4*h P ≤ 5*H)
    (hq : H ≤ h Q ∧ 4*h Q ≤ 5*H)
    (hr : H ≤ h (P+Q) ∧ 4*h (P+Q) ≤ 5*H)
    (hform : ∀ a b : ℤ, h (a • P + b • Q) =
       h P*(a:ℝ)^2 + (h (P+Q)-h P-h Q)*(a:ℝ)*(b:ℝ) + h Q*(b:ℝ)^2)
    {a b : ℤ} (he : a • P + b • Q = 0) : a = 0 ∧ b = 0 := by
  have e := height_det (x:=(a:ℝ)) (y:=(b:ℝ)) hp hq hr
  rw [← hform, he, hz, mul_zero] at e
  have e₁ : (a:ℝ)^2 + (b:ℝ)^2 ≤ 0 := nonpos_of_mul_nonpos_right e hH
  have a₀ : (a:ℝ) = 0 := by nlinarith [sq_nonneg (b:ℝ)]
  have b₀ : (b:ℝ) = 0 := by nlinarith [sq_nonneg (a:ℝ)]
  exact ⟨by exact_mod_cast a₀,by exact_mod_cast b₀⟩

#print axioms compare_heights
#print axioms height_det
#print axioms height_independent

end ThreeCubesResearch.ICN.Line.RankThree
