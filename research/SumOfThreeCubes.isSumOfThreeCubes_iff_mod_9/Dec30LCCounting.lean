import Mathlib

/-! Double counting and two bounds for ratios of binomial coefficients. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}


theorem incidence (X : Finset α) (Y : Finset β) (e : α → β → Prop)
    (w : β → ℕ) (out : ∀ x ∈ X, k ≤ (Y.filter (e x)).card)
    (indeg : ∀ y ∈ Y, (X.filter fun x => e x y).card ≤ w y) :
    X.card * k ≤ ∑ y ∈ Y, w y := by
  calc
    _ = ∑ _x ∈ X, k := by simp
    _ ≤ ∑ x ∈ X, (Y.filter (e x)).card := sum_le_sum out
    _ = ∑ y ∈ Y, (X.filter fun x => e x y).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ _ := sum_le_sum indeg

theorem ratio (h : a ≤ R*(b+1-k)) :
    a.choose k ≤ R^k * b.choose k := by
  have z := (Nat.descFactorial_le_pow a k).trans ((Nat.pow_le_pow_left h k).trans
    ((mul_pow R _ k).le.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial b k))))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm (R^k)] at z
  exact Nat.le_of_mul_le_mul_left z (Nat.factorial_pos _)

theorem ratio' (h : R*a ≤ b+1-k) :
    R^k * a.choose k ≤ b.choose k := by
  have z := (Nat.mul_le_mul_left (R^k) (Nat.descFactorial_le_pow a k)).trans
    ((mul_pow R a k).symm.le.trans ((Nat.pow_le_pow_left h k).trans (Nat.pow_sub_le_descFactorial b k)))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm (R^k)] at z
  exact Nat.le_of_mul_le_mul_left z (Nat.factorial_pos _)

#print axioms incidence
#print axioms ratio
#print axioms ratio'

end
end ThreeCubesResearch.LC
