import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted-order estimate in the two-parameter subspace argument. -/

namespace ThreeCubesResearch.ICN.Line

open Finset

private theorem sqrt_step (u t : ℝ) (hu : 0 < u) (ht : 0 ≤ t) :
    2*(t+1)*Real.sqrt (u*(t+1)) ≤
    2*t*Real.sqrt (u*t) + 3*Real.sqrt (u*(t+1)) := by
  let a := Real.sqrt (u*t)
  let b := Real.sqrt (u*(t+1))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := by unfold b; positivity
  have hm : a ≤ b := Real.sqrt_le_sqrt (by nlinarith)
  have ea : a^2 = u*t := Real.sq_sqrt (by positivity)
  have eb : b^2 = u*(t+1) := Real.sq_sqrt (by positivity)
  have e : 2*t*(b-a)*(a+b) = 2*a^2 := by
    calc
      _ = 2*t*(b^2-a^2) := by ring
      _ = _ := by rw [ea,eb]; ring
  change 2*(t+1)*b ≤ 2*t*a + 3*b
  apply le_of_mul_le_mul_right _ (show 0 < a+b by linarith)
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hm),
    mul_nonneg hb.le (sub_nonneg.mpr hm)]

theorem sqrt_sum (u : ℝ) (hu : 0 < u) (m : ℕ) :
    2*m*Real.sqrt (u*m) ≤
      3 * ∑ k ∈ range m, Real.sqrt (u*((k:ℝ)+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    linarith [sqrt_step u m hu (Nat.cast_nonneg m)]

theorem margin {t : ℝ} (hl : 1 ≤ 3*t) (hu : t ≤ 3) :
    3*26*(1+t) < 2*Real.sqrt (2*t*4106) := by
  have hs : (39*(1+t))^2 < 2*t*4106 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have he := (Real.lt_sqrt (show 0 ≤ 39*(1+t) by linarith)).mpr hs
  linarith

theorem weight {t : ℝ} (hl : 1 ≤ 3*t) (hu : t ≤ 3)
    (w : ℕ → ℝ) (hw : ∀ k ∈ range 4106, 0 ≤ w k)
    (count : ∀ k ∈ range 4106, 2*t*((k:ℝ)+1) ≤ (w k+1+t)^2) :
    4106*25*(1+t) < ∑ k ∈ range 4106, w k := by
  have ht : 0 < t := by linarith
  have hb : (∑ k ∈ range 4106, Real.sqrt (2*t*((k:ℝ)+1))) ≤
            ∑ k ∈ range 4106, (w k + (1+t)) := by
    apply sum_le_sum
    intro k hk
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith [hw k hk], by rw [← add_assoc]; exact count k hk⟩
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hb
  have hs := sqrt_sum (2*t) (by linarith) 4106
  push_cast at hs hb
  linarith [margin hl hu]

#print axioms sqrt_sum
#print axioms margin
#print axioms weight

end ThreeCubesResearch.ICN.Line
