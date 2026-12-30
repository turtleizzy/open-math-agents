import Dec29FXAllOverlap

/-! Averaging products of local weights over the interval up to N. -/
namespace ThreeCubesResearch.FX.AllMetric
open Finset

theorem mean_local_weight (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, p.Prime) (hw : ∀ p ∈ s, 0 ≤ w p) :
    (∑ i ∈ range N, ∏ p ∈ s, (1 + if p ∣ i+1 then w p else 0)) ≤
        (N:ℝ) * ∏ p ∈ s, (1 + w p/(p:ℝ)) := by
  simp_rw [prod_one_add]
  rw [sum_comm,mul_sum]
  refine sum_le_sum ?_
  intro t ht
  have h : t ⊆ s := mem_powerset.mp ht
  let m := ∏ p ∈ t, p
  have hpos : 0 < m := prod_pos fun p hp => (hs p (h hp)).pos
  have he (i : ℕ) : (∏ p ∈ t, if p ∣ i+1 then w p else 0) =
            if m ∣ i+1 then (∏ p ∈ t, w p) else 0 := by
    by_cases hd : m ∣ i+1
    · rw [if_pos hd]
      apply prod_congr rfl
      intro p hp
      exact if_pos ((dvd_prod_of_mem _ hp).trans hd)
    · rw [if_neg hd]
      obtain ⟨p,hp,hp'⟩ : ∃ p ∈ t, ¬p ∣ i+1 := by
        by_contra! hall
        exact hd (prod_primes_dvd (i+1) (fun a ha => (hs a (h ha)).prime) hall)
      exact prod_eq_zero hp (if_neg hp')
  simp_rw [he]
  rw [←sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples,prod_div_distrib]
  have hww : 0 ≤ ∏ p ∈ t, w p := prod_nonneg fun i hi => hw i (h hi)
  have hm : 0 < (m:ℝ) := by positivity
  have hm' : (↑(N/m):ℝ) ≤ (N:ℝ)/(m:ℝ) := by
    rw [le_div_iff₀ hm]
    exact_mod_cast Nat.div_mul_le_self N m
  calc
    _ ≤ (N:ℝ)/(m:ℝ) * ∏ p ∈ t, w p := mul_le_mul_of_nonneg_right hm' hww
    _ = _ := by rw [div_mul_eq_mul_div,mul_div_assoc,show (m:ℝ)=∏ p ∈ t,(p:ℝ) by
                  unfold m; rw [Nat.cast_prod]]

#print axioms mean_local_weight

end ThreeCubesResearch.FX.AllMetric
