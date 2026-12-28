import Dec27CRTargetSmall

/-! The two disjoint sets of marks on the same quadratic progression. -/
namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h H K B C D t z y R : ℤ} {d e p : ℕ}

private theorem retain {r : ℤ} (k : ℕ) (s : r ≡ 0 [ZMOD (p:ℤ)^k])
    (D t z : ℤ) : val D t z r ≡ z [ZMOD (p:ℤ)^k] := by
  simpa [val] using ((s.mul_left (6*t)).add_left z).add ((s.pow 2).mul_left (3*D))

theorem Prescription.unmarked (q : Prescription b d e y) (pp : p.Prime)
    (pe : p∣e) : ¬Mark b d p := by
  obtain ⟨g,h,t,u⟩ := q.small pp pe
  unfold Mark
  omega

theorem Frame.target_combine (g : Frame b d h H K B C D t z)
    (q : Prescription b d e y) (s : z ≡ y [ZMOD e])
    (pr : ∀ p : ℕ, p.Prime → p∣d → (p:ℤ)∣R) (M : ℕ) :
    ∃ x P : ℤ, 0≤x ∧ 0<P ∧ ∀ i : ℤ, let r:=x+P*i;
      (∀ p : ℕ, p.Prime → Mark b d p → BaseMark b d p (val D t z r) R) ∧
      val D t z r ≡ y [ZMOD e] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣val D t z r^3-b → p%3=1 ∧ (p>M ∨ p∣d) := by
  let T (p : ℕ) := Mark b d p ∨ p∣e
  let Q (p : ℕ) (r : ℤ) := (Mark b d p → BaseMark b d p (val D t z r) R) ∧
    (p∣e → r ≡ 0 [ZMOD (p:ℤ)^(e.factorization p)])
  let N := max (max M e) (bound b d)
  have hs (p : ℕ) (pp : p.Prime) (_ : p≤N) (hm : T p)
      (r : ℤ) (hr : Q p r) (hd : (p:ℤ)∣val D t z r^3-b) : p%3=1 := by
    rcases hm with hm|pe
    · exact (g.f.plan.good p pp ((hr.1 hm).only pp hm (g.c.move r).mod_residual hd)).1
    exact q.split p pp (by exact_mod_cast pe)
  have ht (p : ℕ) (pp : p.Prime) (_ : p≤N) (hm : T p) :
      ∃ a : ℤ, ∃ k : ℕ, ∀ r : ℤ, r ≡ a [ZMOD (p:ℤ)^k] → Q p r := by
    rcases hm with hm|pe
    · obtain ⟨a,k,ha⟩ := g.base_choose pp hm (pr p pp)
      exact ⟨a,k,fun r hr => ⟨fun _ => ha r hr,fun u => (q.unmarked pp u hm).elim⟩⟩
    exact ⟨0,e.factorization p,fun _ hr => ⟨fun h => (q.unmarked pp pe h).elim,fun _ => hr⟩⟩

  obtain ⟨x,P,hx,hP,hall⟩ := g.c.progression N T Q hs ht
  have hl (p : ℕ) (hm : T p) : p≤N := by
    rcases hm with hm|pe
    · apply le_trans _ (le_max_right _ _)
      rcases hm with rfl|rfl|⟨_,pb⟩|pd
      · unfold bound;omega
      · unfold bound;omega
      · exact bound_b g.f.plan pb
      · exact bound_d g.f.plan pd
    exact (Nat.le_of_dvd q.pos pe).trans ((le_max_right M _).trans (le_max_left _ _))
  refine ⟨x,P,hx,hP,?_⟩
  intro i
  let r := x+P*i
  have marks (p : ℕ) (pp : p.Prime) (hm : T p) : Q p r :=
    (hall i).1 p pp (hl p hm) hm
  have hit : val D t z r ≡ y [ZMOD e] := by
    apply Int.ModEq.trans _ s
    apply Int.modEq_iff_dvd.mpr
    exact assemble_d q.pos (fun p pp pe => (retain _ ((marks p pp (Or.inr pe)).2 pe) _ _ _).dvd)
  refine ⟨fun p pp hm => (marks p pp (Or.inl hm)).1 hm,hit,?_⟩
  intro p pp hd
  have a := (hall i).2 p pp hd
  refine ⟨a.1,a.2.imp (fun t => lt_of_le_of_lt ((le_max_left M e).trans (le_max_left _ _)) t) ?_⟩
  intro hm
  rcases hm with hm|pe
  · exact ((marks p pp (Or.inl hm)).1 hm).only pp hm (g.c.move r).mod_residual hd
  have pd : (p:ℤ)∣(e:ℤ) := by exact_mod_cast pe
  have db : (p:ℤ)∣y^3-b := (((hit.of_dvd pd).pow 3).sub_right b).dvd_iff.mp hd
  exact ((Nat.prime_iff_prime_int.mp pp).not_isUnit (q.right.isUnit_of_dvd' pd db)).elim

#print axioms Frame.target_combine
end ThreeCubesResearch.CRSplit.Full
