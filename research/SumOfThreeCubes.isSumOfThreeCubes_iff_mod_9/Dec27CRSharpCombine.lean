import Dec27CRSharpLift

/-! Preserve the small and level primes while prescribing every
marked prime power of the residual. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

structure SharpTarget (b : ℤ) (d p : ℕ) (Y R : ℤ) : Prop where
  unmarked : ¬p∣d → Target b d p Y
  marked : p∣d → Y^3-b ≡ R [ZMOD (p:ℤ)^(d.factorization p)]

variable {b h H K B C D t z R Y : ℤ} {d p : ℕ}

theorem SharpTarget.only (h : SharpTarget b d p Y R) (hm : Mark b d p)
    (h3 : Y^3-b ≡ 1 [ZMOD 3]) (hd : (p:ℤ)∣Y^3-b) : p∣d := by
  by_contra np
  exact np ((h.unmarked np).only hm h3 hd)

theorem Frame.sharp_choose (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (hm : Mark b d p) (pr : p∣d → (p:ℤ)∣R) :
    ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] →
      SharpTarget b d p (val D t z r) R := by
  by_cases pd : p∣d
  · have hk := Nat.Prime.factorization_pos_of_dvd pp g.f.plan.pos.ne' pd
    obtain ⟨a,ha⟩ := g.precise pp hk ((pp.pow_dvd_iff_le_factorization
      g.f.plan.pos.ne').mpr le_rfl) (pr pd)
    exact ⟨a,d.factorization p,fun r hr => ⟨fun h => (h pd).elim,fun _ => ha r hr⟩⟩
  obtain ⟨a,k,ha⟩ := g.choose pp hm
  exact ⟨a,k,fun r hr => ⟨fun _ => ha r hr,fun h => (pd h).elim⟩⟩

theorem Frame.sharp_combine (g : Frame b d h H K B C D t z)
    (pr : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)∣R) (M : ℕ) (L : ℤ) :
    ∃ r : ℤ, L<val D t z r ∧
      (∀ p : ℕ, p.Prime → Mark b d p → SharpTarget b d p (val D t z r) R) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣val D t z r^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  let Q (p : ℕ) (r : ℤ) := SharpTarget b d p (val D t z r) R
  let N := max M (bound b d)
  have hs (p : ℕ) (pp : p.Prime) (_ : p≤N) (hm : Mark b d p)
      (r : ℤ) (hr : Q p r) (hd : (p:ℤ)∣val D t z r^3-b) : p%3=1 :=
    (g.f.plan.good p pp (hr.only hm (g.c.move r).mod_residual hd)).1
  obtain ⟨r,hr,ha,hp⟩ := g.c.specialize N (Mark b d) Q hs
    (fun p pp _ hm => g.sharp_choose pp hm (pr p pp)) L
  have hl (p : ℕ) (hm : Mark b d p) : p≤N := by
    apply le_trans _ (le_max_right _ _)
    rcases hm with rfl|rfl|⟨_,pb⟩|pd
    · unfold bound;omega
    · unfold bound;omega
    · exact bound_b g.f.plan pb
    · exact bound_d g.f.plan pd
  refine ⟨r,hr,fun p pp hm => ha p pp (hl p hm) hm,?_⟩
  intro p pp hd
  have h := hp p pp hd
  refine ⟨h.1,h.2.imp (fun t => lt_of_le_of_lt (le_max_left _ _) t) ?_⟩
  exact fun hm => (ha p pp (hl p hm) hm).only hm (g.c.move r).mod_residual hd

#print axioms Frame.sharp_combine

end ThreeCubesResearch.CRSplit.Full
