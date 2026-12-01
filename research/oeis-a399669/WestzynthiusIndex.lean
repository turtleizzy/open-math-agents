import PrimeRecurrence
import FormalConjecturesForMathlib.NumberTheory.PrimeGap

/-! Translation from a gap ending at a prime to the successive prime indices
and the log-index normalization of the classical Westzynthius variant. -/
namespace A399669.Westzynthius
open Filter Real Topology

private lemma indexed_gap {q n : ℕ} (hq : 3<q) (he : Nat.nth Nat.Prime (n+1)=q) :
    primeGap n=priorGap q := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : Nat.nth Nat.Prime n<q := he ▸ hmono (Nat.lt_succ_self n)
  have heq : Nat.nth Nat.Prime n=lastOddPrime (q-1) := by
    apply le_antisymm
    · exact le_lastOddPrime (Nat.prime_nth_prime n) (by omega)
    · apply Nat.le_nth_of_lt_nth_succ _ (lastOddPrime_prime _)
      rw [he]
      have := lastOddPrime_bound (q-1)
      omega
  rw [primeGap,priorGap,he,heq]

/-- No asymptotic comparison of log p_n and log n is needed in this direction.
For each arbitrarily large gap, the index is smaller than the ending prime. -/
theorem indexed_westzynthius_of_prior
    (h : ∀ K N : ℕ, ∃ q, N<q ∧ 3<q ∧ q.Prime ∧ (K:ℝ)*log q<(priorGap q:ℝ)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => (primeGap (n i):ℝ)/log (n i)) atTop atTop := by
  have high (K : ℕ) : ∃ n : ℕ, K≤n ∧ (K:ℝ)<(primeGap n:ℝ)/log n := by
    obtain ⟨q,hk,hq,hprime,hgap⟩ := h K (Nat.nth Nat.Prime (max 2 K+1))
    let j := Nat.count Nat.Prime q
    have hj : Nat.nth Nat.Prime j=q := Nat.nth_count hprime
    have hm : max 2 K+1<j := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.1 (hj.symm ▸ hk)
    let n := j-1
    have hn : n+1=j := by dsimp [n];omega
    have hnk : K≤n := by dsimp [n];omega
    have hn2 : 1<n := by dsimp [n];omega
    have he : Nat.nth Nat.Prime (n+1)=q := hn ▸ hj
    have hnq : n≤q := by have := Nat.add_two_le_nth_prime (n+1);rw [he] at this;omega
    have hn' : 1<(n:ℝ) := by exact_mod_cast hn2
    refine ⟨n,hnk,(lt_div_iff₀ (log_pos hn')).2 ?_⟩
    rw [indexed_gap hq he]
    exact (mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by exact_mod_cast hnq))
      (Nat.cast_nonneg K)).trans_lt hgap
  choose u hu hu' using high
  obtain ⟨φ,hφ,hmono⟩ := strictMono_subseq_of_id_le hu
  have hh : Tendsto (fun i : ℕ => (primeGap (u i):ℝ)/log (u i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hu' i).le) tendsto_natCast_atTop_atTop
  exact ⟨u ∘ φ,hmono,hh.comp hφ.tendsto_atTop⟩

end A399669.Westzynthius
#print axioms A399669.Westzynthius.indexed_westzynthius_of_prior
