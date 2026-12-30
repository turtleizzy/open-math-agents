import Dec30LCMany

/-! A truncated first moment suffices to control every downward step. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

theorem clip (a : s ≤ L*(d+1-k)) (b : B*(R+k) ≤ d+1-k)
    (c : (B*L)^k ≤ h) (n : ℕ) :
    B^k * min (s.choose k) (n * (R+k).choose k) ≤ min n h * d.choose k := by
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · apply (Nat.mul_le_mul_left _ (min_le_right ..)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (ratio' b)
  apply (Nat.mul_le_mul_left _ (min_le_left ..)).trans
  apply (Nat.mul_le_mul_left _ (ratio a)).trans
  rw [←mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_right _ c

variable {X : Finset (Finset ℕ)} {basket : Finset ℕ → Finset α}

theorem downward (f : Finset ℕ → α) (sat : α → Finset ℕ)
    (g : ∀ I ∈ X, I ⊆ S ∧ d ≤ I.card ∧ I ⊆ sat (f I) ∧
      (sat (f I) \ I).card ≤ R ∧ ∀ J, rise k J I → f I ∈ basket J)
    (a : S.card ≤ L*(d+1-k)) (b : B*(R+k) ≤ d+1-k)
    (c : (B*L)^k ≤ h) (p : k ≤ d) :
    B^k * X.card ≤ ∑ J ∈ S.powerset, min (basket J).card h := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos p)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (drops f sat g)).trans
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun _ _ => clip a b c _

#print axioms downward

end
end ThreeCubesResearch.LC
