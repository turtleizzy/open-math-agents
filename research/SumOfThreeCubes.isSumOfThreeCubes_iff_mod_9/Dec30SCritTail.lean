import Dec30SCritSupply

/-! Iteration of the gap estimate. The output is an exact dyadic bound
for the fraction of large-gap vertices in a finite Boolean cube. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open Stride Finset

variable {P : Vec} {m : ℤ} {n N : ℕ} {T B : Bits}

theorem large_mono {g h q : ℤ} (l : h ≤ g) (f : Large P q g) :
    Large P q h := by
  rcases f with ⟨u,a⟩|⟨u,a⟩
  · exact .inl ⟨u,a.mono l⟩
  · exact .inr ⟨u,a.mono l⟩

/-- Hypotheses on the full cube. The bit set T is permitted to be larger
than the prime supply. The modulus m may contain primes from T. -/
structure Setup (P : Vec) (m : ℤ) (T B : Bits) (N : ℕ) : Prop where
  pos : 0 < m
  primes : Primes T
  unit : UnitAt P (modulus m T)
  supply : cubeSet N B ⊆ T
  top : ∀ x ⊆ T, ¬ Large P (modulus m x) (threshold (N+1))

theorem Setup.above (a : Setup P m T B N) (h : N < n) :
    #(tail P m T (threshold n)) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s,k⟩ := mem_tail.mp hx
  exact a.top x s (large_mono (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (Nat.pow_le_pow_left h 4)) k)

theorem Setup.descend (a : Setup P m T B N) (hn : 16 ≤ n) (h : n ≤ N) (b : #B ≤ dim n)
    (next : #(tail P m T (threshold (n^2))) * 2^(target (n^2)) ≤ 2^#T) :
    #(tail P m T (threshold n)) * 2^(target n) ≤ 2^#T := by
  obtain ⟨S,s,t⟩ := block_exists hn h b
  have e := t.extend hn (s.trans a.supply) a.primes a.pos a.unit
  rw [pow_succ 2 (target n),← mul_assoc] at e
  omega

theorem Setup.count (a : Setup P m T B N) (hn : 16 ≤ n) (b : #B ≤ dim n) :
    #(tail P m T (threshold n)) * 2^(target n) ≤ 2^#T := by
  suffices ∀ r n : ℕ, N+1 ≤ n+r → 16 ≤ n → #B ≤ dim n →
      #(tail P m T (threshold n)) * 2^(target n) ≤ 2^#T by
    exact this (N+1) n (by omega) hn b
  intro r
  induction r with
  | zero =>
    intro n e _ _
    rw [a.above (show N < n by omega),zero_mul]
    exact Nat.zero_le _
  | succ r ih =>
    intro n e h d
    by_cases k : N < n
    · rw [a.above k,zero_mul]
      exact Nat.zero_le _
    have u : n+1 ≤ n^2 := by nlinarith
    refine a.descend h (by omega) d (ih (n^2) (by omega) (by omega) ?_)
    exact d.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (Nat.pow_le_pow_left (by omega : n ≤ n^2) 2))

/-- Every g ≥ 2^(n^4) is admissible. Both successive-minimum ratios
are included in this single count. -/
theorem gap_tail (a : Setup P m T B N) (hn : 16 ≤ n) (b : #B ≤ 2^(n^2))
    {g : ℤ} (hg : 2^(n^4) ≤ g) :
    #(tail P m T g) * 2^(n^4-12*n^3) ≤ 2^#T := by
  apply le_trans _ (a.count hn b)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  obtain ⟨s,k⟩ := mem_tail.mp hx
  exact mem_tail.mpr ⟨s,large_mono hg k⟩

#print axioms Setup.descend
#print axioms Setup.count
#print axioms gap_tail

end ThreeCubesResearch.SCrit.Dyadic
