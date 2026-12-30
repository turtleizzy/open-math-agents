import Dec30LCDrop

/-! Incoming moves can use any valid label at the target, even when the minimizer changes. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

variable {X : Finset (Finset ℕ)} {f : Finset ℕ → α}
  {sat : α → Finset ℕ} {basket : Finset ℕ → Finset α}

theorem drop_many (f : Finset ℕ → α) (sat : α → Finset ℕ)
    (h : ∀ I ∈ X, I ⊆ S ∧ I ⊆ sat (f I) ∧ (sat (f I) \ I).card ≤ R ∧
      f I ∈ basket J ∧ rise k J I) :
    X.card ≤ min (S.card.choose k) ((basket J).card * (R+k).choose k) := by
  apply le_min
  · exact (drop_in (X:=X) (S:=S) (J:=J) (k:=k) fun I v =>
      ⟨(h I v).2.2.2.2,(h I v).1⟩).trans (Nat.choose_le_choose _ (card_le_card sdiff_subset))
  have b (z) (_ : z ∈ basket J) :
      (X.filter fun I => f I = z).card ≤ (R+k).choose k := by
    apply drop_one (A:=sat z) (J:=J)
    intro I v
    obtain ⟨u,rfl⟩ := mem_filter.mp v
    obtain ⟨_,a,c,_,t⟩ := h I u
    exact ⟨t,a,c⟩
  have t := sum_le_sum b
  rw [sum_card_fiberwise_eq_card_filter X (basket J) f,filter_eq_self.mpr
    (fun I v => (h I v).2.2.2.1),sum_const,smul_eq_mul] at t
  exact t

theorem drops (f : Finset ℕ → α) (sat : α → Finset ℕ)
    (h : ∀ I ∈ X, I ⊆ S ∧ d ≤ I.card ∧ I ⊆ sat (f I) ∧
      (sat (f I) \ I).card ≤ R ∧ ∀ J, rise k J I → f I ∈ basket J) :
    X.card * d.choose k ≤
      ∑ J ∈ S.powerset, min (S.card.choose k) ((basket J).card * (R+k).choose k) := by
  apply incidence X S.powerset (fun I J => rise k J I)
  · exact fun I v => drop_out (h I v).1 (h I v).2.1
  intro J _
  apply drop_many f sat
  intro I v
  obtain ⟨u,a⟩ := mem_filter.mp v
  obtain ⟨i,_,e,t,g⟩ := h I u
  exact ⟨i,e,t,g J a,a⟩

#print axioms drops

end
end ThreeCubesResearch.LC
