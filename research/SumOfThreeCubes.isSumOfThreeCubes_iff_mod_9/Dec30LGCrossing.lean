import Dec30LGRectangle

/-! A connected path of good sites crosses the rectangle whenever bad labels separate the vertical sides. -/
namespace ThreeCubesResearch.LG

open ThreeCubesResearch.Axes Finset
open ThreeCubesResearch.Axes.Color
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n : ℕ} {G S : Site → Prop} {x y z : Site}


theorem crossing
    (west : ∀ x, Inside m n x → ¬ G x → x.1=0 → S x)
    (eastEdge : ∀ x, Inside m n x → ¬ G x → x.1=m → ¬ S x)
    (step : ∀ x y, Inside m n x → Inside m n y → ¬ G x → ¬ G y →
      Near x y → S x → S y) :
    ∃ y, y.2=n ∧ FromBase m n G y := by
  by_contra z
  apply Axes.square (code m n G S) (m+n+1)
  · simp [code]
  · intro i r
    exact (north_at r).2.1 (Or.inl rfl)
  · intro j r
    exact (east_at (Nat.zero_le m) r).2 (Or.inl rfl)
  · intro a b c ab ac bc g h k
    obtain ⟨hb,nb,w⟩ := north_at h
    have bi : Inside m n (tile n b) := ⟨hb,min_le_right _ _⟩
    have bu := front_bad hb g ab nb
    have bs : S (tile n b) := w.elim (west _ bi bu) (fun v => v.2)
    have l : b.1 ≠ m := fun eq => eastEdge _ bi bu eq bs
    have hc : c.1 ≤ m := by unfold Near at bc;omega
    have ci : Inside m n (tile n c) := ⟨hc,min_le_right _ _⟩
    have u := east_at hc k
    have cu := front_bad hc g ac u.1
    exact u.2 (Or.inr ⟨cu,step _ _ bi ci bu cu (tile_near _ bc) bs⟩)
  intro a e h
  obtain ⟨l,r⟩ := start_at h
  exact z ⟨tile n a,by simp only [tile];omega,r.resolve_left (by omega)⟩

#print axioms crossing

end
end ThreeCubesResearch.LG
