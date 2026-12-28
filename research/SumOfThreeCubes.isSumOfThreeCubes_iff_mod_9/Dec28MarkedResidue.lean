import Dec28MarkedLocal

/-! An inner parameter of fixed parity vanishing to the required odd precision. -/
namespace ThreeCubesResearch.CubicBalance

open ResidualTransfer

structure BaseResidue (n : ℤ) (P : ℕ) (t : ℤ) : Prop where
  parity : t ≡ n+1 [ZMOD 2]
  vanish : ∀ p : ℕ, p.Prime → 2<p → p≤P → digits p ∣ t

variable {n t u : ℤ} {P M : ℕ}

theorem base_residue (r : Range n P M) : ∃ t : ℤ, BaseResidue n P t := by
  obtain ⟨t,ht⟩ := mix_int P (fun p => if p=2 then n+1 else 0) (fun _ => 3)
  have s := r.seven
  refine ⟨t,?_,?_⟩
  · have a : t ≡ n+1 [ZMOD 8] := by simpa using ht 2 Nat.prime_two (by omega)
    exact a.of_dvd (by decide)
  intro p hp gt hl
  have e := ht p hp hl
  rw [if_neg (show p≠2 by omega)] at e
  apply dvd_trans _ (e.dvd_iff.mpr (dvd_zero _))
  by_cases h : p=3
  · subst p;decide
  rw [digits,if_neg h]
  exact dvd_pow_self _ (by decide)

theorem BaseResidue.trans (h : BaseResidue n P t) (r : Range n P M)
    (e : t ≡ u [ZMOD M]) : BaseResidue n P u := by
  have s := r.seven
  have m₂ : (2:ℤ)∣(M:ℤ) := by simpa using (r.primes Nat.prime_two).mpr (by omega)
  refine ⟨(e.of_dvd m₂).symm.trans h.parity,?_⟩
  intro p hp gt hl
  suffices dv : digits p ∣ (M:ℤ) from (e.of_dvd dv).dvd_iff.mp (h.vanish p hp gt hl)
  unfold digits
  split
  · exact_mod_cast r.ram
  exact (r.primes hp).mpr hl

#print axioms base_residue
#print axioms BaseResidue.trans

end ThreeCubesResearch.CubicBalance
