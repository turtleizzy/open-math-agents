import RecurrencePairs
import WestzynthiusGaps

namespace A399669
open Finset Real

/-- At a prime partner q>3, a prime summand survives exactly those histories shorter
than half the gap back to q's previous odd prime. -/
theorem prime_survives_iff {p n q : ℕ} (pp : p.Prime) (hq : q.Prime) (h3 : 3<q) (hs : 2*n+2=p+q) (H : ℕ) :
    p∈newAcross H n ↔ H<priorGap q/2 := by
  rw [←gap_survival_iff q H hq h3]
  constructor
  · intro h j hj
    have hp := (mem_filter.1 h).2.2.2 j hj
    rwa [show 2*n+2-2*j-p=q-2*j by omega] at hp
  · intro h
    refine mem_filter.2 ⟨mem_range.2 (by omega),pp,?_,?_⟩
    · rwa [show 2*n+2-p=q by omega]
    · intro j hj
      rw [show 2*n+2-2*j-p=q-2*j by omega]
      exact h j hj

/-- Superlogarithmic prime gaps imply arbitrarily late returns of the *fixed*
odd prime summand p after arbitrarily large multiples of the logarithmic mean scale.
At each displayed return, the equivalence covers every history length H. -/
theorem prime_long_returns_of_prime_gaps
    (gaps : ∀ K N : ℕ, ∃ q, N<q ∧ 3<q ∧ q.Prime ∧ (K:ℝ)*log q < (priorGap q:ℝ))
    (p : ℕ) (pp : p.Prime) (p2 : 2<p) (K B : ℕ) : ∃ n k : ℕ, B<n ∧ k<n ∧
      p∈newAcross 0 k ∧ p∈counts n ∧
      (K:ℝ)*log n < (n-k:ℕ) ∧
      (∀ j : ℕ, k<j → j<n → p∉newAcross 0 j) ∧
      (∀ H : ℕ, p∈newAcross H n ↔ H<n-k) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (exp 1)
  obtain ⟨q,hqB,h3,hq,hbig⟩ := gaps (2*(K+1)) (max (max (2*B+2) M) p)
  obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
  let n := (p+q-2)/2
  have hs : 2*n+2=p+q := by dsimp [n];omega
  have hnB : B<n := by dsimp [n];omega
  have hnq : n≤q := by dsimp [n];omega
  have he := priorGap_even hq h3
  have he' : 2*((priorGap q/2:ℕ):ℝ)=(priorGap q:ℝ) := by exact_mod_cast he
  have hlog : 1<log (q:ℝ) := (lt_log_iff_exp_lt (by exact_mod_cast hq.pos)).2
    (hM.trans (by exact_mod_cast (show M<q by omega)))
  have hg : 1<(priorGap q/2:ℕ) := by
    push_cast at hbig
    have : (1:ℝ)<((priorGap q/2:ℕ):ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (by linarith : 0≤log (q:ℝ))]
    exact_mod_cast this
  have hcur := (prime_survives_iff pp hq h3 hs 0).2 (by omega)
  have hp3 := (prime_survives_iff pp hq h3 hs 1).2 hg
  rw [newAcross_one] at hp3
  obtain ⟨k,hkn,hk,hgap,hinter⟩ := preceding_index n p hcur (by omega)
  have heq : 2*n+2-p=q := by omega
  rw [heq] at hgap
  refine ⟨n,k,hnB,hkn,hk,hp3,?_,hinter,fun H => by rw [hgap];exact prime_survives_iff pp hq h3 hs H⟩
  rw [hgap]
  have hln : log (n:ℝ)≤log (q:ℝ) := log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hnq)
  have hkl := mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α:=ℝ) K)
  push_cast at hbig
  nlinarith


/-- Every fixed odd prime has arbitrarily late returns after gaps exceeding
any prescribed multiple of the logarithm of the return index. -/
theorem prime_long_returns (p : ℕ) (pp : p.Prime) (p2 : 2<p) (K B : ℕ) :
    ∃ n k : ℕ, B<n ∧ k<n ∧ p∈newAcross 0 k ∧ p∈counts n ∧
      (K:ℝ)*log n < (n-k:ℕ) ∧
      (∀j : ℕ,k<j → j<n → p∉newAcross 0 j) ∧
      (∀H : ℕ,p∈newAcross H n ↔ H<n-k) :=
  prime_long_returns_of_prime_gaps Westzynthius.superlog_prime_gaps p pp p2 K B

/-- The first odd prime itself exhibits the arbitrarily long returns. -/
theorem three_long_returns (K B : ℕ) :
    ∃ n k : ℕ, B<n ∧ k<n ∧ 3∈newAcross 0 k ∧ 3∈counts n ∧
      (K:ℝ)*log n < (n-k:ℕ) ∧
      (∀j : ℕ,k<j → j<n → 3∉newAcross 0 j) ∧
      (∀H : ℕ,3∈newAcross H n ↔ H<n-k) :=
  prime_long_returns 3 (by decide) (by decide) K B

end A399669
#print axioms A399669.prime_survives_iff
#print axioms A399669.prime_long_returns_of_prime_gaps
#print axioms A399669.prime_long_returns
#print axioms A399669.three_long_returns
