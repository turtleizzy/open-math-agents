import Dec27CRFullCombine

/-! A split cubic residual with prescribed divisors, avoiding all undesired
small primes, and with local conditions on its cube base. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b : ℤ} {d : ℕ}

/-- For every nonzero signed level b and every eligible split divisor d
coprime to 42b, choose a cube base Y. Its residual can be required to
have no other prime divisors up to any bound. All prime divisors split.
The cube base is one at all primes of the level above three. -/
theorem prescribed (f : Plan b d) (M : ℕ) (L : ℤ) :
    ∃ Y : ℤ, L<Y ∧ Y ≡ b+1 [ZMOD 3] ∧ Y%2=1-b%2 ∧
      (b%2=1 → 4∣Y) ∧ IsCoprime Y b ∧
      (∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]) ∧
      GoodSeven b Y ∧ (9∣b → (Y^3-b)%27=1) ∧ (d:ℤ)∣Y^3-b ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  obtain ⟨h,ih⟩ := f.input
  obtain ⟨H,K,B,C,D,t,z,g⟩ := ih.frame
  obtain ⟨r,hr,ht,hp⟩ := g.combine (max M b.natAbs) L
  let Y := val D t z r
  have cr := (g.move r).c
  have kh : K ≡ h [ZMOD 3] := by
    simpa using (g.ratio.of_dvd (mod_three b d)).trans (g.c.s.hmod.mul_left h)
  have he : Y ≡ b+1 [ZMOD 3] := cr.mod_z.trans (kh.trans ih.three)
  have cp : IsCoprime Y b := by
    apply coprime_of_prime
    intro p pp py pb
    have h₀ := hp p pp (dvd_sub (dvd_pow py (by decide)) pb)
    rcases h₀.2 with hl|pd
    · have ne := f.nz
      have hd : p∣b.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr pb
      have := Nat.le_of_dvd (by omega) hd
      omega
    · exact (f.good p pp pd).2.1 pb
  refine ⟨Y,hr,he,parity cr.parity,cr.four,cp,?_,?_,?_,?_,?_⟩
  · intro p pp gt pb
    exact (ht p pp (Or.inr (Or.inr (Or.inl ⟨gt,pb⟩)))).level gt pb
  · exact (ht 7 (by decide) (Or.inr (Or.inl rfl))).seven rfl
  · exact (ht 3 Nat.prime_three (Or.inl rfl)).nine rfl
  · exact assemble_d f.pos (fun p pp pd => (ht p pp (Or.inr (Or.inr (Or.inr pd)))).power pd)
  · intro p pp hd
    have he := hp p pp hd
    exact ⟨he.1,he.2.imp_left (fun gt => lt_of_le_of_lt (le_max_left _ _) gt)⟩

#print axioms prescribed

end ThreeCubesResearch.CRSplit.Full
