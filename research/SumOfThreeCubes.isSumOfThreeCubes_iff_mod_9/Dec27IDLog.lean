import Dec27IDMass

/-! Comparing prime valuations with the factorial. The saving at inert
primes exceeds the combined cost of the exceptional indices in the block. -/

noncomputable section
namespace ThreeCubesResearch.ID
open Finset Filter

variable {p v B N H : ℕ} {a b n : ℤ} {A : ℕ → ℕ}

private theorem log_eq (hv : v ≠ 0) (hs : ∀ p : ℕ, p.Prime → p ∣ v → p ≤ B) :
    Real.log v = ∑ p ∈ Nat.primesLE B, (v.factorization p:ℝ) * Real.log p := by
  have ht := Nat.prod_factorization_pow_eq_self hv
  unfold Finsupp.prod at ht
  rw [Nat.support_factorization] at ht
  calc
    _ = Real.log (↑(∏ p ∈ v.primeFactors, p^v.factorization p):ℝ) := by rw [ht]
    _ = ∑ p ∈ v.primeFactors, (v.factorization p:ℝ) * Real.log p := by
      rw [Nat.cast_prod, Real.log_prod]
      · simp only [Nat.cast_pow,Real.log_pow]
      intro p hp
      exact_mod_cast (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := by
      apply sum_subset
      · intro p hp
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primesLE.mpr ⟨hs p hp hd,hp⟩
      intro p hp hnot
      have hd : ¬p ∣ v := fun h => hnot (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primesLE.mp hp).2,h,hv⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]

private theorem floor_factorial (hp : p.Prime) (hle : p ≤ N) :
    N * (Real.log p / p) ≤ 2 * (N.factorial.factorization p:ℝ) * Real.log p := by
  have hfac : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    simpa only [pow_one] using single_le_sum (s:=Ico 1 (Nat.log p N + 2))
      (f:=fun i => N / p^i) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr ⟨le_refl 1,by omega⟩)
  have hle' : N ≤ 2 * N.factorial.factorization p * p := by
    have h := Nat.div_add_mod N p
    have ht := Nat.mod_lt N hp.pos
    have hp' := Nat.le_mul_of_pos_right p (Nat.div_pos hle hp.pos)
    rw [mul_comm p] at h hp'
    rw [mul_assoc]
    have := Nat.mul_le_mul_right p hfac
    omega
  have hcast : (N:ℝ) ≤ 2 * (N.factorial.factorization p:ℝ) * p := by exact_mod_cast hle'
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← mul_div_assoc,div_le_iff₀ hp']
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hcast (Real.log_natCast_nonneg p)
    _ = _ := by ring

private theorem Sample.term (h : Sample n b a A N H) (hh : H ≠ 0) (hp : p.Prime) :
    ((∏ i ∈ range N, A i).factorization p:ℝ) * Real.log p +
      N * (if p ≤ N then weight p else 0) ≤
    3 * ((N.factorial.factorization p:ℝ) * Real.log p) + 3 * Real.log H := by
  have hl : 0 ≤ Real.log (p:ℝ) := Real.log_natCast_nonneg p
  have hb : (Nat.log p H:ℝ)*Real.log p ≤ Real.log H := by
    rw [←Real.log_pow, ←Nat.cast_pow]
    apply Real.log_le_log
    · exact_mod_cast pow_pos hp.pos _
    exact_mod_cast Nat.pow_log_le_self p hh
  rw [Nat.factorization_prod_apply (fun i hi => (h.bound i hi).1)]
  have hc : (↑(∑ i ∈ range N, (A i).factorization p):ℝ) ≤
      (mult p:ℝ) * ((N.factorial.factorization p:ℝ) + (Nat.log p H:ℝ)) := by
    exact_mod_cast h.cost hp
  have hc' := mul_le_mul_of_nonneg_right hc hl
  by_cases hi : p % 3 = 2
  · simp only [mult,if_pos hi,Nat.cast_one,one_mul] at hc'
    simp only [weight,if_pos hi]
    split
    case isTrue he => linarith only [hc',hb,Real.log_natCast_nonneg H,floor_factorial hp he]
    have hn : 0 ≤ (N.factorial.factorization p:ℝ) * Real.log p := by positivity
    linarith only [hn,hc',hb,Real.log_natCast_nonneg H]
  simp only [mult,if_neg hi,Nat.cast_ofNat] at hc'
  simp only [weight,if_neg hi,ite_self,mul_zero,add_zero]
  linarith only [hc',hb]


theorem Sample.large_factor (h : Sample n b a A N H) (hh : H ≠ 0)
    (hlo : ∀ i ∈ range N, N^3 ≤ A i) (hnb : N ≤ B)
    (margin : 3 * (B.primeCounting:ℝ) * Real.log H <
        N * ∑ p ∈ Nat.primesLE N, weight p) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ∈ range N, p ∣ A i := by
  by_contra! hn
  have hnP : ∀ p : ℕ, p.Prime → p ∣ (∏ i ∈ range N, A i) → p ≤ B := by
    intro p hp hd
    obtain ⟨i,hi,hi'⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff A).mp hd
    exact le_of_not_gt fun ht => hn p hp ht i hi hi'
  have hnF : ∀ p : ℕ, p.Prime → p ∣ N.factorial → p ≤ B := by
    intro p hp hd
    rw [Nat.factorial_eq_prod_range_add_one] at hd
    obtain ⟨i,hi,hi'⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
    exact (Nat.le_of_dvd (Nat.succ_pos _) hi').trans ((mem_range.mp hi).trans_le hnb)
  have h0 : (∏ i ∈ range N, A i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi => (h.bound i hi).1
  have hprod : N.factorial^3 ≤ ∏ i ∈ range N, A i := by
    calc
      _ ≤ (N^N)^3 := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
      _ = ∏ _ ∈ range N, N^3 := by rw [prod_const,card_range,←pow_mul,←pow_mul,mul_comm N]
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) hlo
  have hl : 3 * Real.log (N.factorial:ℝ) ≤ Real.log (↑(∏ i ∈ range N, A i):ℝ) := by
    have hcast : ((N.factorial:ℝ)^3) ≤ (↑(∏ i ∈ range N, A i):ℝ) := by exact_mod_cast hprod
    have := Real.log_le_log (pow_pos (by exact_mod_cast Nat.factorial_pos _) _) hcast
    simpa only [Real.log_pow,Nat.cast_ofNat] using this
  have hf : (Nat.primesLE B).filter (fun p => p ≤ N) = Nat.primesLE N := by
    ext p
    rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hnb,h.2⟩,h.1⟩⟩
  have total := sum_le_sum (s:=Nat.primesLE B) (fun p hp =>
    h.term hh (Nat.mem_primesLE.mp hp).2)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,hf,
    ←mul_sum,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting,
    ←log_eq h0 hnP,←log_eq (Nat.factorial_ne_zero _) hnF] at total
  linarith only [hl,margin,total]

#print axioms Sample.large_factor
end ThreeCubesResearch.ID
