import Dec29FXDerivativeSlice

/-! A finite-level pruning inequality with variable loss probabilities
and variable levels at which the conditional bounds hold. The additional
error permits parent exceptions and an arbitrary extra covering. -/
namespace ThreeCubesResearch.FX.Little

open Finset

def survival (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (1-3*u i)

variable {A u : ℕ → ℝ} {p : ℕ → ℕ}

theorem survival_step (u : ℕ → ℝ) (n : ℕ) :
    survival u (n+1) = survival u n * (1-3*u n) := by
  exact prod_range_succ _ _

theorem survival_pos (hu : ∀ i, 3*u i < 1) (n : ℕ) : 0 < survival u n :=
  prod_pos fun i _ => sub_pos.mpr (hu i)

theorem retain (hi : 1 ≤ A 0)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, 3*u i < 1)
    (hp : ∀ i, p i ≤ i)
    (hgap : ∀ i, survival u (p i) ≤ 2 * survival u i)
    (hA : ∀ i, A i - A (i+1) ≤ u i * A (p i) + u i * survival u i) (n : ℕ) :
    0 < A n ∧ survival u n ≤ A n ∧
      ∀ j ≤ n, A j * survival u n ≤ A n * survival u j := by
  induction n with
  | zero =>
      have h0 : survival u 0 = 1 := by simp [survival]
      refine ⟨lt_of_lt_of_le zero_lt_one hi, h0.le.trans hi, ?_⟩
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj]
  | succ n ih =>
      have hn := survival_pos hu' n
      have hparent : A (p n) ≤ 2 * A n := by
        apply le_of_mul_le_mul_right _ hn
        calc
          _ ≤ A n * survival u (p n) := ih.2.2 (p n) (hp n)
          _ ≤ A n * (2 * survival u n) :=
            mul_le_mul_of_nonneg_left (hgap n) ih.1.le
          _ = _ := by ring
      have hstep : A n * (1-3*u n) ≤ A (n+1) := by
        linarith only [hA n, mul_le_mul_of_nonneg_left hparent (hu n),
          mul_le_mul_of_nonneg_left ih.2.1 (hu n)]
      have hstep' : survival u (n+1) ≤ A (n+1) := by
        rw [survival_step]
        exact (mul_le_mul_of_nonneg_right ih.2.1 (sub_nonneg.mpr (hu' n).le)).trans hstep
      refine ⟨(survival_pos hu' _).trans_le hstep',hstep',?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with hj|hj
      · rw [hj]
      calc
        _ = (A j * survival u n) * (1-3*u n) := by rw [survival_step]; ring
        _ ≤ (A n * survival u j) * (1-3*u n) :=
          mul_le_mul_of_nonneg_right (ih.2.2 j (Nat.le_of_lt_succ hj)) (sub_nonneg.mpr (hu' n).le)
        _ = A n * (1-3*u n) * survival u j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hstep (survival_pos hu' j).le

#print axioms retain

end ThreeCubesResearch.FX.Little
