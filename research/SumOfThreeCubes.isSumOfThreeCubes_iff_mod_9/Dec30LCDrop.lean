import Dec30LCRise

/-! The number of predecessor sets for a single compatible label. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

variable {X : Finset (Finset ℕ)}

theorem drop_out (si : I ⊆ S) (b : d ≤ I.card) :
    d.choose k ≤ (S.powerset.filter fun J => rise k J I).card := by
  apply (Nat.choose_le_choose k b).trans
  rw [←card_powersetCard]
  apply card_le_card_of_injOn (fun K => I \ K)
  · intro K u
    obtain ⟨v,y⟩ := mem_powersetCard.mp u
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans si),sdiff_subset,?_⟩
    rwa [Finset.sdiff_sdiff_eq_self v]
  intro K u L v a
  have d := (mem_powersetCard.mp u).1
  have e := (mem_powersetCard.mp v).1
  exact (Finset.sdiff_sdiff_eq_self d).symm.trans
    ((congrArg (fun x => I \ x) a).trans (Finset.sdiff_sdiff_eq_self e))

theorem drop_in (h : ∀ I ∈ X, rise k J I ∧ I ⊆ S) :
    X.card ≤ (S \ J).card.choose k := by
  rw [←card_powersetCard]
  apply card_le_card_of_injOn (fun I => I \ J)
  · intro I u
    obtain ⟨⟨_,y⟩,v⟩ := h I u
    exact mem_powersetCard.mpr ⟨fun _ a => mem_sdiff.mpr
      ⟨v (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩,y⟩
  intro I u K v e
  exact (Finset.sdiff_union_of_subset (h I u).1.1).symm.trans
    ((congrArg (fun x => x ∪ J) e).trans (Finset.sdiff_union_of_subset (h K v).1.1))

theorem drop_one (h : ∀ I ∈ X, rise k J I ∧ I ⊆ A ∧ (A \ I).card ≤ R) :
    X.card ≤ (R+k).choose k := by
  rcases X.eq_empty_or_nonempty with g|⟨I,l⟩
  · simp [g]
  apply (drop_in fun I e => ⟨(h I e).1,(h I e).2.1⟩).trans
  apply Nat.choose_le_choose
  obtain ⟨⟨y,a⟩,b,t⟩ := h I l
  have z := card_le_card y
  rw [card_sdiff_of_subset y] at a
  rw [card_sdiff_of_subset b] at t
  rw [card_sdiff_of_subset (y.trans b)]
  omega

#print axioms drop_out
#print axioms drop_one

end
end ThreeCubesResearch.LC
