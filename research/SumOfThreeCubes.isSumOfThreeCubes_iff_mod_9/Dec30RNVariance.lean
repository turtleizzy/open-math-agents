import Dec30RNPair

/-! Mean square of the deviation for an arbitrary set of allowed slopes. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p


def err (S : Finset (Plane p)) (w : Trip F) :=
  if regular w then (∑ u ∈ S, score w u) / S.card else 0

def mass (S : Finset (Plane p)) (w : Trip F) := 1 + err S w

theorem moments (S : Finset (Plane p)) :
    ∑ w : Trip F, (∑ u ∈ S, score w u)^2 ≤ S.card * (p:ℝ)^4 := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _u ∈ S, (p:ℝ)^4) (sum_le_sum fun u _ => ?_) (by simp)
  rw [sum_comm]
  apply (sum_le_sum fun v (_ : v ∈ S) => orthogonal u v).trans
  simp only [sum_ite_eq]
  split <;> simp

theorem err_square (S : Finset (Plane p)) (many : p^2 ≤ 24*S.card) :
    ∑ w, (err S w)^2 ≤ 24*(p:ℝ)^2 := by
  have b : (p:ℝ)^2 ≤ 24*S.card := by exact_mod_cast many
  have h : 0 < (S.card:ℝ) := by
    have hp := Fact.out (p:=p.Prime)
    have : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    nlinarith
  calc
    _ ≤ ∑ w : Trip F, (∑ u ∈ S, score w u)^2/(S.card:ℝ)^2 := by
      refine sum_le_sum fun w _ => ?_
      rw [err]
      split
      · rw [div_pow]
      · rw [zero_pow (by decide : (2:ℕ)≠0)]
        positivity
    _ ≤ _ := by
      rw [← sum_div,div_le_iff₀ (by positivity)]
      apply (moments S).trans
      linarith [mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ S.card * (p:ℝ)^2 by positivity)]

#print axioms moments
#print axioms err_square

end
end ThreeCubesResearch.RN
