import Dec30LadderMeet
import Mathlib.FieldTheory.RatFunc.Basic

/-! Overlapping curves force a fixed reduced function that holds at some sample at every scale. -/
namespace ThreeCubesResearch.Ladder

open Polynomial

variable {t : ℕ}

/-- Consecutive families have a common curve. -/
def Overlap (t : ℕ) (f g : Slots t → Sample) : Prop :=
  ∃ R : Curve t, (∀ i, Fits R.P R.Q (f i)) ∧ (∀ i, Fits R.P R.Q (g i))

theorem chain (f : ℕ → Slots t → Sample) (a : ∀ h, Distinct (f h))
    (b : ∀ h, Overlap t (f h) (f (h+1))) :
    ∃ P Q : ℚ[X], IsCoprime P Q ∧ Q≠0 ∧ ∀ h, ∃ i, Fits P Q (f h i) := by
  choose R r s using b
  have n (h) : (R h).Q≠0 := ordinary (a h) _ (r h)
  let F : RatFunc ℚ := algebraMap _ _ (R 0).P / algebraMap _ _ (R 0).Q
  have e : ∀ h, F.num * (R h).Q = (R h).P * F.denom := by
    intro h
    induction h with
    | zero => exact (RatFunc.num_mul_eq_mul_denom_iff (n 0)).mpr rfl
    | succ h ih =>
      have eq := cross (a (h+1)) _ _ (s h) (r (h+1))
      apply mul_left_cancel₀ (n h)
      linear_combination (R (h+1)).Q*ih + F.denom*eq
  refine ⟨F.num,F.denom,F.isCoprime_num_denom,F.denom_ne_zero,fun h => ?_⟩
  have ok : ∃ i, (R h).Q.eval (dir (f h i))≠0 := by
    by_contra bad
    push Not at bad
    exact n h (many (a h) (by have := (R h).right;omega) bad)
  obtain ⟨i,hi⟩ := ok
  exact ⟨i,pass (e h) hi (r h i)⟩

#print axioms chain

end ThreeCubesResearch.Ladder
