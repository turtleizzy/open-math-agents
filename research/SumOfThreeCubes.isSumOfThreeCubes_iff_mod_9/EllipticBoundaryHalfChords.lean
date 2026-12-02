import CubicPath

/-! Group identities for splitting an ordinary plane-cubic chord.  For a finite
boundary, three explicit sets of differences are all possible boundary collisions. -/
namespace ThreeCubesResearch.EllipticBoundaryHalfChords

variable {G : Type*} [AddCommGroup G]

def source (H h x : G) : G := H - h - (x + x)

def excluded (H : G) (D : Set G) (h : G) : Prop :=
  ∃ s ∈ D, ∃ t ∈ D,
    h = t - s ∨ h = H - t - (s + s) ∨ h = -(H - t - (s + s))

theorem chord (H h x : G) : source H h x + x + (x + h) = H := by
  unfold source
  abel

theorem lift (H a h : G) (halves : ∃ x, x + x = H - a - h) :
    ∃ x, source H h x = a ∧ a + x + (x + h) = H := by
  obtain ⟨x, hx⟩ := halves
  have hs : source H h x = a := by unfold source; rw [hx]; abel
  exact ⟨x, hs, hs ▸ chord H h x⟩

/-- No pair of the three maps meets the boundary at the same parameter. -/
theorem separated (H h : G) (D : Set G) (good : ¬ excluded H D h) (x : G) :
    ¬ (x ∈ D ∧ x + h ∈ D) ∧
    ¬ (x ∈ D ∧ source H h x ∈ D) ∧
    ¬ (x + h ∈ D ∧ source H h x ∈ D) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩
    exact good ⟨x, hx, x + h, hy, Or.inl (by abel)⟩
  · rintro ⟨hx, ha⟩
    exact good ⟨x, hx, source H h x, ha,
      Or.inr (Or.inl (by unfold source; abel))⟩
  · rintro ⟨hy, ha⟩
    exact good ⟨x + h, hy, source H h x, ha,
      Or.inr (Or.inr (by unfold source; abel))⟩

#print axioms chord
#print axioms lift
#print axioms separated
end ThreeCubesResearch.EllipticBoundaryHalfChords
