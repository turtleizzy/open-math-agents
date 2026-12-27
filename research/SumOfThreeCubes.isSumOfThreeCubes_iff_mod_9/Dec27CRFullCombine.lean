import Dec27CRFullMultiplier

/-! Combining the level-prime tests, marked powers and the split sieve. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

def Mark (b : ℤ) (d p : ℕ) : Prop :=
  p=3 ∨ p=7 ∨ (3<p ∧ (p:ℤ)∣b) ∨ p∣d

structure Target (b : ℤ) (d p : ℕ) (Y : ℤ) : Prop where
  nine : p=3 → 9∣b → (Y^3-b)%27=1
  seven : p=7 → GoodSeven b Y
  level : 3<p → (p:ℤ)∣b → Y ≡ 1 [ZMOD p]
  power : p∣d → (p:ℤ)^(d.factorization p)∣Y^3-b

variable {b h H K B C D t z Y : ℤ} {d p : ℕ}

theorem good_at_level (e : Y ≡ 1 [ZMOD 7]) (d : (7:ℤ)∣b) : GoodSeven b Y := by
  have h := e.pow 3
  unfold Int.ModEq at h
  norm_num at h
  unfold GoodSeven
  omega

theorem Frame.choose (g : Frame b d h H K B C D t z)
    (pp : p.Prime) (hm : Mark b d p) :
    ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] →
      Target b d p (val D t z r) := by
  by_cases pd : p∣d
  · obtain ⟨gt,p7,pb⟩ := g.f.plan.avoid_small pp pd
    have hk := Nat.Prime.factorization_pos_of_dvd pp g.f.plan.pos.ne' pd
    obtain ⟨a,ha⟩ := g.multiplier pp hk ((pp.pow_dvd_iff_le_factorization g.f.plan.pos.ne').mpr le_rfl)
    exact ⟨a,d.factorization p,fun r hr =>
      ⟨fun h => by omega,fun h => (p7 h).elim,fun _ h => (pb h).elim,fun _ => ha r hr⟩⟩
  by_cases p3 : p=3
  · subst p
    by_cases nb : 9∣b
    · obtain ⟨a,ha⟩ := g.nine nb
      exact ⟨a,2,fun r hr => ⟨fun _ _ => ha r hr,by simp,by simp,fun h => (pd h).elim⟩⟩
    exact ⟨0,0,fun _ _ => ⟨fun _ h => (nb h).elim,by simp,by simp,fun h => (pd h).elim⟩⟩
  have gt : 3<p := by unfold Mark at hm;omega
  by_cases pb : (p:ℤ)∣b
  · obtain ⟨a,ha⟩ := g.level pp gt pb
    refine ⟨a,1,fun r hr =>
      ⟨fun h => (p3 h).elim,?_,fun _ _ => ha r hr,fun h => (pd h).elim⟩⟩
    intro h
    subst p
    exact good_at_level (ha r hr) pb
  have p7 : p=7 := by unfold Mark at hm;tauto
  subst p
  obtain ⟨a,ha⟩ := g.at_seven
  exact ⟨a,1,fun r hr =>
    ⟨fun h => (p3 h).elim,fun _ => ha r hr,fun _ h => (pb h).elim,fun h => (pd h).elim⟩⟩

theorem Target.only (h : Target b d p Y) (hm : Mark b d p)
    (h3 : Y^3-b ≡ 1 [ZMOD 3]) (hd : (p:ℤ)∣Y^3-b) : p∣d := by
  rcases hm with rfl|rfl|⟨gt,pb⟩|pd
  · unfold Int.ModEq at h3
    omega
  · have := (h.seven rfl).1
    omega
  · have d1 := ((h.level gt pb).pow 3).dvd_iff.mp (by simpa using dvd_add hd pb)
    have dp : p∣1 := by exact_mod_cast (show (p:ℤ)∣1 by simpa using d1)
    have := Nat.eq_one_of_dvd_one dp
    omega
  · exact pd

theorem Frame.combine (g : Frame b d h H K B C D t z) (M : ℕ) (L : ℤ) :
    ∃ r : ℤ, L<val D t z r ∧
      (∀ p : ℕ, p.Prime → Mark b d p → Target b d p (val D t z r)) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣val D t z r^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  let Q (p : ℕ) (r : ℤ) := Target b d p (val D t z r)
  let N := max M (bound b d)
  have hs (p : ℕ) (pp : p.Prime) (_ : p≤N) (hm : Mark b d p)
      (r : ℤ) (hr : Q p r) (hd : (p:ℤ)∣val D t z r^3-b) : p%3=1 :=
    (g.f.plan.good p pp (hr.only hm (g.c.move r).mod_residual hd)).1
  obtain ⟨r,hr,ha,hp⟩ := g.c.specialize N (Mark b d) Q hs (fun _ pp _ hm => g.choose pp hm) L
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

#print axioms Frame.combine

end ThreeCubesResearch.CRSplit.Full
