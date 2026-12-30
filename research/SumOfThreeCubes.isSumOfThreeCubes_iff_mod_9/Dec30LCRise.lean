import Dec30LCCounting

/-! Upward moves through a Boolean cube by selecting an arbitrary subset of matching coordinates. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

variable {X Y : Finset (Finset ℕ)}

def rise (t : ℕ) (I J : Finset ℕ) : Prop := I ⊆ J ∧ (J \ I).card = t

theorem rise_out (d : Disjoint A I) (b : R ≤ A.card)
    (h : ∀ K ∈ powersetCard t A, I ∪ K ∈ Y) :
    R.choose t ≤ (Y.filter (rise t I)).card := by
  apply (Nat.choose_le_choose t b).trans
  rw [←card_powersetCard]
  have eq (K) (u : K ∈ powersetCard t A) : (I ∪ K) \ I = K := by
    have sep := (mem_powersetCard.mp u).1
    ext p
    simp only [mem_sdiff,mem_union]
    have l : p ∈ K → p ∉ I := fun hp => disjoint_left.mp d (sep hp)
    tauto
  apply card_le_card_of_injOn (fun K => I ∪ K)
  · intro K u
    exact mem_filter.mpr ⟨h K u,subset_union_left,by rw [eq K u];exact (mem_powersetCard.mp u).2⟩
  intro K u L v a
  exact (eq K u).symm.trans ((congrArg (fun x => x \ I) a).trans (eq L v))

theorem rise_in (a : J ⊆ S) :
    (X.filter fun I => rise t I J).card ≤ S.card.choose t := by
  rw [←card_powersetCard]
  apply card_le_card_of_injOn (fun I => J \ I)
  · intro I u
    have z := (mem_filter.mp u).2
    exact mem_powersetCard.mpr ⟨sdiff_subset.trans a,z.2⟩
  intro I u K v e
  have i := (mem_filter.mp u).2.1
  have j := (mem_filter.mp v).2.1
  exact (Finset.sdiff_sdiff_eq_self i).symm.trans
    ((congrArg (fun x => J \ x) e).trans (Finset.sdiff_sdiff_eq_self j))

theorem upward (sy : Y ⊆ S.powerset) (z : t ≤ R)
    (h : ∀ I ∈ X, ∃ A, Disjoint A I ∧ R ≤ A.card ∧ ∀ K ∈ powersetCard t A, I ∪ K ∈ Y)
    (bound : S.card ≤ L*(R+1-t)) : X.card ≤ Y.card * L^t := by
  have e := incidence X Y (rise t) (fun _ => S.card.choose t)
    (k:=R.choose t) (fun I u => by
      obtain ⟨A,d,b,i⟩ := h I u
      exact rise_out d b i)
    (fun _ v => rise_in (mem_powerset.mp (sy v)))
  rw [sum_const,smul_eq_mul] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos z)
  rw [mul_assoc]
  exact e.trans (Nat.mul_le_mul_left _ (ratio bound))

#print axioms upward

end
end ThreeCubesResearch.LC
