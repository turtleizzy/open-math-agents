import Mathlib

/-! A consecutive binomial rank computation over a field via polynomial interpolation. -/
namespace ThreeCubesResearch.IX.AuxRows

open Polynomial Finset

variable {K : Type*} [Field K]

private noncomputable def rowPoly (a b : ℕ → K) (d i : ℕ) : K[X] :=
  ∏ j ∈ range d, (X - C (if j < i then a j else b j))

private lemma step {a b : ℕ → K} {d i : ℕ} (hi : i < d) (x : K) :
    eval x (rowPoly a b d (i+1)) * (x-b i) =
      eval x (rowPoly a b d i) * (x-a i) := by
  let f (k j : ℕ) := x - (if j < k then a j else b j)
  have he (k : ℕ) : eval x (rowPoly a b d k) = ∏ j ∈ range d, f k j := by
    simp [rowPoly, eval_prod, f]
  have hh : ∏ j ∈ (range d).erase i, f (i+1) j = ∏ j ∈ (range d).erase i, f i j := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    have : j < i+1 ↔ j < i := by omega
    simp [f, this]
  rw [he, he, ← prod_erase_mul _ _ (mem_range.mpr hi),
      ← prod_erase_mul (range d) (f i) (mem_range.mpr hi), hh]
  have hf : f (i+1) i = x - a i := by simp [f]
  have hi' : f i i = x - b i := by simp [f]
  rw [hf, hi', mul_assoc, mul_assoc, mul_comm (x-a i)]

private lemma at_base {a b : ℕ → K} {d i : ℕ}
    (ha : ∀ j < i, a j ≠ a i) (hb : ∀ j, i ≤ j → j < d → b j ≠ a i) :
    eval (a i) (rowPoly a b d i) ≠ 0 := by
  rw [rowPoly, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  rw [eval_sub, eval_X, eval_C]
  split
  · exact sub_ne_zero.mpr (ha _ ‹_›).symm
  · exact sub_ne_zero.mpr (hb _ (by omega) (mem_range.mp hj)).symm

/-- Consecutive rows of the binomial matrix can be handled by a
general rational recurrence over an arbitrary field. -/
theorem rows {d : ℕ} (a b : ℕ → K) (x : Fin (d+1) → K)
    (M : Fin (d+1) → ℕ → K) (c : ℕ → K)
    (ha : ∀ i ≤ d, ∀ j < i, a j ≠ a i)
    (hb : ∀ i ≤ d, ∀ j, i ≤ j → j < d → b j ≠ a i)
    (hx : Function.Injective x)
    (hx' : ∀ j, ∀ i < d, x j ≠ b i)
    (h0 : ∀ j, M j 0 ≠ 0)
    (hs : ∀ j, ∀ i < d, M j (i+1) * (x j - b i) = M j i * (x j - a i))
    (h : ∀ j, ∑ i ∈ range (d+1), c i * M j i = 0) :
    ∀ i ≤ d, c i = 0 := by
  let P := fun i => rowPoly a b d i
  let f := ∑ i ∈ range (d+1), C (c i) * P i
  have hdeg : f.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans ?_
    unfold P rowPoly
    refine (natDegree_prod_le _ _).trans ?_
    simp
  have hr (j : Fin (d+1)) (i : ℕ) (hi : i ≤ d) :
      eval (x j) (P i) * M j 0 = M j i * eval (x j) (P 0) := by
    induction i with
    | zero => ring
    | succ i ih =>
      apply mul_right_cancel₀ (sub_ne_zero.mpr (hx' j i hi))
      rw [mul_right_comm, step (a := a) (b := b) hi,
        mul_right_comm, ih (by omega), mul_right_comm (M j (i+1)), hs j i hi]
      ring
  have he (z : K) : eval z f = ∑ i ∈ range (d+1), c i * eval z (P i) := by
    simp [f, eval_finsetSum]
  have hf : f = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hx
    · intro j
      apply mul_right_cancel₀ (h0 j)
      rw [he, Finset.sum_mul, zero_mul, ← zero_mul (eval (x j) (P 0)), ← h j, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [mul_assoc, hr _ _ (Nat.le_of_lt_succ (mem_range.mp hi)), mul_assoc]
    · simpa using Nat.lt_succ_of_le hdeg
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hi' : i ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le hi)
    have he' := he (a i)
    rw [hf, eval_zero, sum_eq_single_of_mem i hi'] at he'
    · exact (mul_eq_zero.mp he'.symm).resolve_right (at_base (ha i hi) (hb i hi))
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with hl|hl
      · rw [ih _ hl (hl.le.trans hi), zero_mul]
      · have hi'' : i < d := by
          have := mem_range.mp hj
          omega
        unfold P rowPoly
        rw [eval_prod]
        have hz : eval (a i) (X - C (if i < j then a i else b i)) = 0 := by simp [hl]
        rw [Finset.prod_eq_zero (mem_range.mpr hi'') hz, mul_zero]

#print axioms rows

end ThreeCubesResearch.IX.AuxRows
