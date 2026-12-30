import Dec30RNVariance

/-! The local mean and absolute moment estimates. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


structure Law (p : ℕ) [NeZero p] (e : Trip (ZMod p) → ℝ) : Prop where
  zero : ∀ x y : ZMod p, ∑ z : ZMod p, e (x,y,z) = 0
  abs : ∀ w, |e w| ≤ 24
  pos : ∀ w, 0 ≤ 1 + e w
  l1 : (∑ w, |e w|)^2 ≤ 24*(p:ℝ)^5

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

theorem zero_sum (S : Finset (Plane p)) (x y : F) :
    ∑ z : F, err S (x,y,z) = 0 := by
  have e (u : Plane p) (z : F) : val (x,y,z) u = 0 ↔ z = -(x*u.1+y*u.2) := by
    simp only [val]
    constructor <;> intro h <;> linear_combination h
  have h (u : Plane p) : ∑ z : F, score (x,y,z) u = 0 := by
    simp only [score,test,e,sum_sub_distrib,←mul_sum]
    simp [ZMod.card]
  by_cases a : x ≠ 0 ∨ y ≠ 0
  · have aa (z : F) : regular (x,y,z) := a
    simp only [err,aa,if_true,←sum_div]
    rw [sum_comm]
    simp [h]
  simp [err,regular,a]

theorem first_moment (S : Finset (Plane p)) (many : p^2 ≤ 24*S.card) :
    (∑ w, |err S w|)^2 ≤ 24*(p:ℝ)^5 := by
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun w => |err S w|)
  simp only [sq_abs,card_univ,Trip,Fintype.card_prod,ZMod.card,Nat.cast_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (err_square S many) (by positivity)).trans_eq (by ring))

#print axioms zero_sum
#print axioms first_moment

end
end ThreeCubesResearch.RN
