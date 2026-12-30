import Dec29SwitchCover

/-! Producing eleven distinct indices with the same pair of labels. -/
namespace ThreeCubesResearch.Switch

open Finset

def width (E L : ℕ) := (L+1)^E*(L+1)*10+1

variable {E L Y : ℕ}

theorem select {S : Finset ℕ} (s : S.card≤(L+1)^E) (f : ℕ → ℕ × ℕ)
    (hf : ∀ i < width E L, f i∈S ×ˢ Finset.range (L+1)) :
    ∃ j : ℕ → ℕ, ∃ d r : ℕ, (∀ i≤10, j i< width E L ∧ f (j i)=(d,r)) ∧
      ∀ i k, i< k → k≤10 → j i < j k := by
  have m : (S ×ˢ Finset.range (L+1)).card * 10 < (Finset.range (width E L)).card := by
    rw [card_product,card_range,card_range]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s))
  obtain ⟨⟨d,r⟩,_,h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f:=f)
    (fun i hi => hf i (mem_range.mp hi)) m
  obtain ⟨W,sub,c⟩ := exists_subset_card_eq (show 11≤_ from h)
  let J := W.orderEmbOfFin c
  let j (i : ℕ) := if a : i<11 then J ⟨i,a⟩ else 0
  refine ⟨j,d,r,fun i hi => ?_,fun i k h k' => ?_⟩
  · have z := sub (W.orderEmbOfFin_mem c ⟨i,by omega⟩)
    rw [mem_filter,mem_range] at z
    simpa only [j,dif_pos (by omega : i<11),J] using z
  · unfold j
    rw [dif_pos (by omega : i<11),dif_pos (by omega : k<11)]
    exact J.strictMono (show (⟨i,_⟩ : Fin 11) < ⟨k,_⟩ from h)

#print axioms select

end ThreeCubesResearch.Switch
