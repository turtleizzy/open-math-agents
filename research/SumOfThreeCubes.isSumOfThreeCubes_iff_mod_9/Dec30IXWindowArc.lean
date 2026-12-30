import Mathlib

/-! The coefficient comparisons in the opposite-gap argument. -/
namespace ThreeCubesResearch.IX.Window

open Polynomial

/-- Divide truncated products at an archimedean unit coefficient.
The geometric factor costs bounded logarithms for bounded degree. -/
theorem truncated {u v : ℕ → ℝ} {N : ℕ} {A W : ℝ}
    (hA : 0 ≤ A)
    (hunit : 1 ≤ |u 0|) (hu : ∀ n, |u n| ≤ A)
    (h : ∀ n < N, |∑ j ∈ Finset.range (n+1), u (n-j) * v j| ≤ W) :
    ∀ n < N, |v n| ≤ W*(1+A)^n := by
  have hs : ∀ n, (∑ j ∈ Finset.range n, A * (W*(1+A)^j)) + W = W*(1+A)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hm := h n hn
    rw [Finset.sum_range_succ, Nat.sub_self] at hm
    let a := ∑ j ∈ Finset.range n, u (n-j) * v j
    have ht : |a| ≤ ∑ j ∈ Finset.range n, A * (W*(1+A)^j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [abs_mul]
      exact mul_le_mul (hu _) (ih j hj' (hj'.trans hn)) (abs_nonneg _) hA
    calc
      |v n| ≤ |u 0 * v n| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hunit
      _ = |(a + u 0*v n) - a| := by ring_nf
      _ ≤ |a + u 0*v n| + |a| := abs_sub _ _
      _ ≤ W + (∑ j ∈ Finset.range n, A * (W*(1+A)^j)) :=
        add_le_add hm ht
      _ = _ := by rw [add_comm, hs]

/-- A coefficient of the leading reduction sitting strictly before
the comparison with the third term would have to be a nonzero
integer with its valuation above its logarithmic size. -/

theorem forbidden {I M D A β k v : ℝ}
    (hL : I-M < k*D) (hU : k*D ≤ I-A+β)
    (h : M+k*D ≤ I ∨ (min I (M+k*D) ≤ v+k*D ∧ v < A-β)) :
    False := by
  rcases h with hm | ⟨hm,hv⟩
  · linarith
  · rw [min_eq_left (show I ≤ M+k*D by linarith)] at hm
    linarith

#print axioms truncated
#print axioms forbidden

end ThreeCubesResearch.IX.Window
