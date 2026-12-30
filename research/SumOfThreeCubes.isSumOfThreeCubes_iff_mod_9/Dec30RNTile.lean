import Dec30RNBlock

/-! Counting complete intervals and the last partial interval. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {D Y : ℕ} {a : ℤ} {f : ℤ → ℝ} {L : ℝ}

theorem cut (f : ℤ → ℝ) (a : ℤ) (d : D ≤ Y) :
    ∑ x ∈ block a Y, f x =
    (∑ x ∈ block a D, f x) + ∑ x ∈ block (a+D) (Y-D), f x := by
  unfold block
  rw [show a+(D:ℤ)+↑(Y-D)=a+Y by omega, ←sum_union (Ico_disjoint_Ico_consecutive ..),
    Ico_union_Ico_eq_Ico (by omega) (by omega)]

theorem remainder (h : 0 < D) (z : ∀ t, ∑ x ∈ block t D, f x = 0)
    (l : 0 ≤ L) (m : ∀ x, f x ≤ L) (a : ℤ) (Y : ℕ) :
    ∑ x ∈ block a Y, f x ≤ D*L := by
  induction Y using Nat.strong_induction_on generalizing a with
  | h Y ih =>
    by_cases d : D ≤ Y
    · rw [cut f a d,z,zero_add]
      exact ih _ (show Y-D < Y by omega) _
    exact (sum_le_sum fun x (_ : x ∈ block a Y) => m x).trans (by
      rw [sum_const,block_card,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt (lt_of_not_ge d)) l)

theorem fill (h : 0 < D) (z : ∀ t, ∑ x ∈ block t D, f x = L)
    (m : ∀ x, 0 ≤ f x) (a : ℤ) (Y : ℕ) :
    (D:ℝ) * ∑ x ∈ block a Y, f x ≤ ((Y:ℝ)+D)*L := by
  induction Y using Nat.strong_induction_on generalizing a with
  | h Y ih =>
    by_cases d : D ≤ Y
    · rw [cut f a d,z]
      have j := ih (Y-D) (by omega) (a+D)
      rw [Nat.cast_sub d] at j
      linarith
    have e : ∑ x ∈ block a Y, f x ≤ L := by
      rw [← z a]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        apply mem_Ico.mpr
        have := mem_Ico.mp hx
        omega) fun x _ _ => m x
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) Y])
        (by rw [← z a];exact sum_nonneg fun _ _ => m _))

#print axioms remainder
#print axioms fill

end
end ThreeCubesResearch.RN
