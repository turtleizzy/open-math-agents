import Mathlib.Data.Fintype.Basic

/-! A two-colour pattern in eleven consecutive positions.
Only the first nine are needed to exhibit a pattern. -/

namespace ThreeCubesResearch.UnitCubes

def Hit (c0 c1 c2 c3 c4 c5 c6 : Bool) : Prop :=
  (c0 = c1 ∧ c2 = c3 ∧ c4 = c5) ∨
  (c0 = c1 ∧ c2 = c3 ∧ c3 = c5 ∧ c5 = c6) ∨
  (c0 = c1 ∧ c1 = c3 ∧ c3 = c4 ∧ c5 = c6) ∨
  (c0 = c1 ∧ c1 = c2 ∧ c3 = c4) ∨
  (c0 = c2 ∧ c1 = c3 ∧ c3 = c4 ∧ c5 = c6) ∨
  (c0 = c1 ∧ c2 = c3 ∧ c3 = c5 ∧ c4 = c6) ∨
  (c0 = c2 ∧ c3 = c5 ∧ c4 = c6) ∨
  (c0 = c2 ∧ c1 = c3 ∧ c4 = c6) ∨
  (c0 = c1 ∧ c2 = c4 ∧ c3 = c5 ∧ c5 = c6) ∨
  (c0 = c2 ∧ c2 = c3 ∧ c3 = c5 ∧ c5 = c6) ∨
  (c0 = c1 ∧ c0 = c2 ∧ c1 = c2 ∧ c2 = c4) ∨
  (c0 = c2 ∧ c1 = c3 ∧ c3 = c5)
deriving Decidable

set_option maxHeartbeats 1200000 in
private theorem table : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Bool,
      Hit c0 c1 c2 c3 c4 c5 c6 ∨
      Hit c1 c2 c3 c4 c5 c6 c7 ∨
      Hit c2 c3 c4 c5 c6 c7 c8 ∨
      Hit c3 c4 c5 c6 c7 c8 c9 ∨
      Hit c4 c5 c6 c7 c8 c9 c10 := by
  decide +kernel

theorem cover (c : ℕ → Bool) :
    ∃ i : ℕ, i ≤ 4 ∧ Hit (c i) (c (i+1)) (c (i+2)) (c (i+3))
      (c (i+4)) (c (i+5)) (c (i+6)) := by
  rcases table (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) with h|h|h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩
  · exact ⟨4,by decide,h⟩

end ThreeCubesResearch.UnitCubes
