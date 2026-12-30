import Dec30PellGridResidue

/-! Adding a finite set of cubic residue tests preserves the openness and permutation conditions. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

theorem meet {Q : Test} (h : Stable P) (g : Stable Q) :
    Stable (fun a b c d => P a b c d ∧ Q a b c d) := by
  constructor
  · exact fun x => ⟨h.swap x.1,g.swap x.2⟩
  · exact fun x => ⟨h.turn x.1,g.turn x.2⟩
  intro a b c d x
  obtain ⟨i,hi,ri⟩ := h.neighborhood x.1
  obtain ⟨j,hj,rj⟩ := g.neighborhood x.2
  refine ⟨i*j,mul_ne_zero hi hj,?_⟩
  intro A B C D aa bb cc dd
  have u : i ∣ i*j := dvd_mul_right _ _
  have v : j ∣ i*j := dvd_mul_left _ _
  exact ⟨ri _ _ _ _ (u.trans aa) (u.trans bb) (u.trans cc) (u.trans dd),
    rj _ _ _ _ (v.trans aa) (v.trans bb) (v.trans cc) (v.trans dd)⟩

def Checks (S : Finset ℕ) (t : ℕ → ℤ) : Test :=
  fun a b c d => ∀ p ∈ S, Check p (t p) a b c d

theorem Checks.stable (S : Finset ℕ) (t : ℕ → ℤ) (h : ∀ p ∈ S, Nat.Prime p) :
    Stable (Checks S t) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold Checks
    simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
    exact ⟨by tauto,by tauto,by intros;exact ⟨1,by decide,by tauto⟩⟩
  | @insert p S _ ih =>
    have m := meet (Check.stable (t p) (h p (Finset.mem_insert_self _ _)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    unfold Checks at m ⊢
    simpa only [Finset.forall_mem_insert] using m

#print axioms meet
#print axioms Checks.stable

end ThreeCubesResearch.PellGrid
