import Dec29FXTiersChild

/-! A multiscale loss bound. Costs charged to different prefix
lengths can be added after weighting by the model survival factors. -/
namespace ThreeCubesResearch.FX.Tiers

open Finset Little

theorem retain_many {A u d : ℕ → ℝ} {c : ℕ → ℕ → ℝ}
    (hi : 1 ≤ A 0) (hu : ∀ i, 3*u i < 1)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i j, 0 ≤ c i j)
    (hcost : ∀ i, d i + ∑ j ∈ range (i+1), c i j * survival u j ≤
                                3*u i * survival u i)
    (hA : ∀ i, A i - A (i+1) ≤ d i + ∑ j ∈ range (i+1), c i j * A j)
    (n : ℕ) :
    0 < A n ∧ survival u n ≤ A n ∧
      ∀ j ≤ n, A j * survival u n ≤ A n * survival u j := by
  induction n with
  | zero =>
      have h0 : survival u 0 = 1 := by simp [survival]
      refine ⟨lt_of_lt_of_le zero_lt_one hi, h0.le.trans hi, ?_⟩
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj]
  | succ n ih =>
      have hn := survival_pos hu n
      have hstep : A n - A (n+1) ≤ 3*u n * A n := by
        apply le_of_mul_le_mul_right _ hn
        calc
          _ ≤ (d n + ∑ j ∈ range (n+1), c n j * A j) * survival u n :=
            mul_le_mul_of_nonneg_right (hA n) hn.le
          _ ≤ (d n + ∑ j ∈ range (n+1), c n j * survival u j) * A n := by
            rw [add_mul,add_mul,sum_mul,sum_mul]
            refine add_le_add (mul_le_mul_of_nonneg_left ih.2.1 (hd n))
                    (sum_le_sum fun j hj => ?_)
            rw [mul_assoc,mul_assoc,mul_comm (survival u j)]
            exact mul_le_mul_of_nonneg_left
              (ih.2.2 j (Nat.le_of_lt_succ (mem_range.mp hj))) (hc n j)
          _ ≤ 3 * u n * survival u n * A n :=
            mul_le_mul_of_nonneg_right (hcost n) ih.1.le
          _ = _ := by ring
      have hm : A n * (1-3*u n) ≤ A (n+1) := by linarith only [hstep]
      have hstep' : survival u (n+1) ≤ A (n+1) := by
        rw [survival_step]
        exact (mul_le_mul_of_nonneg_right ih.2.1 (sub_nonneg.mpr (hu n).le)).trans hm
      refine ⟨(survival_pos hu _).trans_le hstep',hstep',?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with hj|hj
      · rw [hj]
      calc
        _ = (A j * survival u n) * (1-3*u n) := by rw [survival_step]; ring
        _ ≤ (A n * survival u j) * (1-3*u n) :=
          mul_le_mul_of_nonneg_right (ih.2.2 j (Nat.le_of_lt_succ hj))
            (sub_nonneg.mpr (hu n).le)
        _ = A n * (1-3*u n) * survival u j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (survival_pos hu j).le

#print axioms retain_many

end ThreeCubesResearch.FX.Tiers
