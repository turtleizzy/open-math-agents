import Dec30QCDrawEnvelope

/-! A positive score that detects simultaneous failures on arbitrary nonempty subfamilies. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {X : Type} [DecidableEq X]
    {s : Finset ℕ} {E : ℕ → Finset X} {a H ρ : ℝ} {M R : ℕ}

noncomputable def score (a H : ℝ) (E : ℕ → Finset X) (s : Finset ℕ) (x : X) : ℝ :=
  1 + H * ∑ q ∈ s, if x ∈ E q then (q:ℝ)^a else 0

theorem score_min (hp : 0 < H) (a : ℝ) (E : ℕ → Finset X) (s : Finset ℕ) (x : X) :
    1 ≤ score a H E s x := by
  unfold score
  exact le_add_of_nonneg_right (mul_nonneg hp.le (sum_nonneg fun _ _ => by
    split <;> positivity))

theorem score_at {q : ℕ} {x : X} (hp : 0 < H) (a : ℝ) (t : q ∈ s) (h : x ∈ E q) :
    H * (q:ℝ)^a ≤ score a H E s x := by
  unfold score
  apply le_add_of_nonneg_of_le zero_le_one
  apply mul_le_mul_of_nonneg_left _ hp.le
  have z (r) (_ : r ∈ s) : 0 ≤ if x ∈ E r then (r:ℝ)^a else 0 := by
    split <;> positivity
  simpa only [if_pos h] using single_le_sum z t

theorem score_total [Fintype X] (hr : 0 < R) (hρ : 0 < ρ)
    (h : H * ∑ q ∈ s, ((E q).card:ℝ) * (q:ℝ)^a ≤ Fintype.card X * (R:ℝ)^ρ) :
    ∑ x, score a H E s x ≤ 2 * Fintype.card X * (R:ℝ)^ρ := by
  have t : ∀ q : ℕ, (∑ x, if x ∈ E q then (q:ℝ)^a else 0) =
      ((E q).card:ℝ) * (q:ℝ)^a := by
    intro q
    rw [← sum_filter,show univ.filter (fun x => x ∈ E q) = E q by ext; simp,
      sum_const,nsmul_eq_mul]
  simp only [score,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum]
  rw [sum_comm]
  simp only [t]
  have z := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))
    (Real.one_le_rpow (one hr) hρ.le)
  linarith

theorem score_high (hh : 1 ≤ H) {I : Finset (Fin M)} (hi : I.Nonempty)
    (q : Fin M → ℕ) (f : Fin M → X)
    (bad : ∀ i ∈ I, q i ∈ s ∧ f i ∈ E (q i)) (a : ℝ) :
    H * (↑(∏ i ∈ I, q i):ℝ)^a ≤ ∏ i, score a H E s (f i) := by
  have hp := lt_of_lt_of_le zero_lt_one hh
  have pos (i) := (zero_le_one.trans (score_min hp a E s (f i)))
  calc
    _ ≤ H^I.card * (↑(∏ i ∈ I, q i):ℝ)^a := mul_le_mul_of_nonneg_right
      (le_self_pow₀ hh (card_pos.mpr hi).ne') (by positivity)
    _ = ∏ i ∈ I, H * (q i:ℝ)^a := by
      rw [prod_mul_distrib,prod_const,Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
        Nat.cast_prod]
    _ ≤ ∏ i ∈ I, score a H E s (f i) := prod_le_prod (fun _ _ => by positivity)
      fun i e => score_at hp a (bad i e).1 (bad i e).2
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (subset_univ I) (fun i _ => pos i)
      fun _ _ _ => score_min hp _ _ _ _

#print axioms score_high
#print axioms score_total

end Draw

end ThreeCubesResearch.QC
