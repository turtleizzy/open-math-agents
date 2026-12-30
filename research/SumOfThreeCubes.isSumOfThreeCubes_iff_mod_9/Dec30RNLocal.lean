import Dec30RNLaw

/-! The incidence weights are uniformly bounded and satisfy the moment hypotheses. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p


variable {S : Finset (Plane p)}

theorem nonempty (many : p^2 ≤ 24*S.card) : 0 < (S.card:ℝ) := by
  have t := Nat.pow_pos (n:=2) (Fact.out (p:=p.Prime)).pos
  exact_mod_cast (show 0 < S.card by omega)

theorem mass_count (many : p^2 ≤ 24*S.card) (w : Trip F) (r : regular w) :
    (1 + err S w) * S.card = (p:ℝ) * ∑ u ∈ S, test w u := by
  rw [err,if_pos r,add_mul,one_mul,div_mul_cancel₀ _ (nonempty many).ne']
  simp only [score,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  ring

theorem fit (S : Finset (Plane p)) (many : p^2 ≤ 24*S.card) : Law p (err S) := by
  have t (w : Trip F) : 0 ≤ 1+err S w ∧ 1+err S w ≤ 24 := by
    by_cases r : regular w
    · have f (u : Plane p) : 0 ≤ test w u := by unfold test; split <;> simp
      have g : ∑ u ∈ S, test w u ≤ (p:ℝ) := by
        rw [← total_test w r]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => f _
      constructor
      · apply nonneg_of_mul_nonneg_left _ (nonempty many)
        rw [mass_count many w r]
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => f _)
      apply le_of_mul_le_mul_right _ (nonempty many)
      rw [mass_count many w r]
      have b : (p:ℝ)^2 ≤ 24*S.card := by exact_mod_cast many
      nlinarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) p)]
    simp [err,r]
  refine ⟨zero_sum S, fun w => abs_le.mpr ?_, fun w => (t w).1, first_moment S many⟩
  constructor <;> linarith [(t w).1,(t w).2]

#print axioms mass_count
#print axioms fit

end
end ThreeCubesResearch.RN
