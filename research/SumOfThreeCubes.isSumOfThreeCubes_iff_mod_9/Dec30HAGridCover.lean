import Dec30HAGridDegree

/-! Cubical covering lemma. A label constant across touching same-color cells appears on two opposite faces. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

def Near (n : ℕ) (x y : Point) :=
  ∀ i < n, x i ≤ y i+1 ∧ y i ≤ x i+1

theorem near {x y z : Point} (a : Corner (range n) x z) (b : Corner (range n) y z) :
    Near n x y := by
  intro i u
  have g := a i
  have h := b i
  simp [u] at g h
  omega

theorem crossing {α : Type} (p : 0 < N) (c : Point → ℕ) (v : Point → α)
    (h : ∀ x, Cell N n x → c x < n)
    (l : ∀ x y, Cell N n x → Cell N n y → c x = c y → Near n x y → v x = v y) :
    ∃ i < n, ∃ x y, Cell N n x ∧ Cell N n y ∧ c x = i ∧ c y = i ∧
      x i = 0 ∧ y i + 1 = N ∧ v x = v y := by
  by_contra! no
  let high (i) (u : α) := ∃ y, Cell N n y ∧ c y = i ∧ y i + 1 = N ∧ u = v y
  let mark (i) (z : Point) :=
    z i = N ∨ ∃ x, Cell N n x ∧ c x = i ∧ Corner (range n) x z ∧ high i (v x)
  let f : Data := fun i z => if mark i z then 1 else 0
  have r : Faces N f := by
    constructor
    · intro i z g
      apply if_neg
      rintro (e|⟨x,a,t,u,y,b,w,k,j⟩)
      · omega
      have q := (u i).1
      exact no i (t ▸ h x a) x y a b t w (by omega) k j
    intro i z g
    exact if_pos (Or.inl g)
  obtain ⟨x,e,w⟩ := r.unflat n
  let i := c x
  have s : i < n := h x e
  apply w i s (if high i (v x) then 1 else 0)
  intro z a
  have m : mark i z ↔ high i (v x) := by
    refine ⟨?_,fun b => Or.inr ⟨x,e,rfl,a,b⟩⟩
    rintro (g|⟨y,u,j,b,d⟩)
    · have t := a i
      simp [s] at t
      have b := e i s
      exact ⟨x,e,rfl,by omega,rfl⟩
    rw [l x y e u j.symm (near a b)]
    exact d
  unfold f
  simp only [m]

#print axioms crossing

end
end ThreeCubesResearch.HA.Grid
