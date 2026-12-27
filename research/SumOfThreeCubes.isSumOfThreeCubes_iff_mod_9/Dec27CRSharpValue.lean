import Dec27CRSharpCombine

/-! A split cubic residual with prescribed divisors, avoiding all undesired
small primes, and with local conditions on its cube base. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b : ℤ} {d : ℕ}

/-- Prescribe any residue class modulo d which vanishes at each
prime of d. The earlier three-, seven- and level-prime conditions
are retained. -/
theorem sharp_value (f : Plan b d) {R : ℤ}
    (pr : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)∣R) (M : ℕ) (L : ℤ) :
    ∃ Y : ℤ, L<Y ∧ Y ≡ b+1 [ZMOD 3] ∧ Y%2=1-b%2 ∧
      (b%2=1 → 4∣Y) ∧ IsCoprime Y b ∧
      (∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]) ∧
      GoodSeven b Y ∧ (9∣b → (Y^3-b)%27=1) ∧ Y^3-b ≡ R [ZMOD d] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  obtain ⟨h,ih⟩ := f.input
  obtain ⟨H,K,B,C,D,t,z,g⟩ := ih.frame
  obtain ⟨r,hr,ht,hp⟩ := g.sharp_combine pr (max M b.natAbs) L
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
    have nd : ¬p∣d := fun pd => (f.avoid_small pp pd).2.2 pb
    exact ((ht p pp (Or.inr (Or.inr (Or.inl ⟨gt,pb⟩)))).unmarked nd).level gt pb
  · have nd : ¬7∣d := fun pd => (f.avoid_small (by decide) pd).2.1 rfl
    exact ((ht 7 (by decide) (Or.inr (Or.inl rfl))).unmarked nd).seven rfl
  · have nd : ¬3∣d := fun pd => (lt_irrefl 3) (f.avoid_small Nat.prime_three pd).1
    exact ((ht 3 Nat.prime_three (Or.inl rfl)).unmarked nd).nine rfl
  · apply Int.modEq_iff_dvd.mpr
    exact assemble_d f.pos (fun p pp pd => ((ht p pp (Or.inr (Or.inr (Or.inr pd)))).marked pd).dvd)
  · intro p pp hd
    have he := hp p pp hd
    exact ⟨he.1,he.2.imp_left (fun gt => lt_of_le_of_lt (le_max_left _ _) gt)⟩

#print axioms sharp_value

end ThreeCubesResearch.CRSplit.Full
