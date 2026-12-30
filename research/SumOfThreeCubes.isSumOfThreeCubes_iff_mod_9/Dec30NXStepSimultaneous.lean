import Dec30NXStepWeight

/-! Finding simultaneous square values while avoiding any additional short polynomial. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {p r d : ℕ} [hp : Fact p.Prime] {ι : Type*}

theorem simultaneous (h : cutoff r d<p) (f : ι → (ZMod p)[X]) (s : Finset ι)
    (w : s.card≤r) (j : Many f s d) {g : (ZMod p)[X]} (e : g≠0) (l : g.natDegree≤d+4) :
    ∃ x : ZMod p, g.eval x≠0 ∧ ∀ i ∈ s, IsSquare ((f i).eval x) := by
  have v : ∃ x : ZMod p, g.eval x≠0 ∧ weight f s x≠0 := by
    by_contra! a
    have b : ∑ x : ZMod p, weight f s x ≤ ∑ x ∈ zeros g, (2:ℤ)^r := by
      rw [zeros,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro x _
      split
      · exact (weight_le f s x).trans (pow_le_pow_right₀ (by decide) w)
      · rw [a x (by assumption)]
    rw [Finset.sum_const,nsmul_eq_mul] at b
    have z := (zeros_bound e).trans l
    have u := Nat.mul_le_mul_right (2^r) z
    have t := (Nat.mul_le_mul_left (scale r d) u).trans_lt (size h).2
    have y := (weight_lower h f s w j).trans
      (mul_le_mul_of_nonneg_left b (by positivity))
    exact (not_lt_of_ge y) (by exact_mod_cast t)
  obtain ⟨x,a,b⟩ := v
  refine ⟨x,a,?_⟩
  intro i hi
  by_contra k
  exact b (Finset.prod_eq_zero hi (by rw [quadraticChar_neg_one_iff_not_isSquare.mpr k,add_neg_cancel]))

#print axioms simultaneous

end Step

end ThreeCubesResearch.NX
