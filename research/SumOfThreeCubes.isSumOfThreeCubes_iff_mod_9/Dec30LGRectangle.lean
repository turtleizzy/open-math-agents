import Dec30AxesEscape

/-! The frontier of the bottom component in a finite rectangle. -/
namespace ThreeCubesResearch.LG

open ThreeCubesResearch.Axes Finset
open ThreeCubesResearch.Axes.Color
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n : ℕ} {G S : Site → Prop} {x y z : Site}

def Inside (m n : ℕ) (x : Site) := x.1 ≤ m ∧ x.2 ≤ n

def Land (m n : ℕ) (G : Site → Prop) (x : Site) := Inside m n x ∧ G x

def FromBase (m n : ℕ) (G : Site → Prop) (x : Site) :=
  Land m n G x ∧ ∃ y, Land m n G y ∧ y.2=0 ∧ Linked (Land m n G) y x

def tile (n : ℕ) (x : Site) : Site := (x.1,min (x.2-1) n)

def code (m n : ℕ) (G S : Site → Prop) (x : Site) : Color :=
  if m < x.1 then east else
  if x.2=0 ∨ FromBase m n G (tile n x) then start else
  if x.1=0 ∨ (¬ G (tile n x) ∧ S (tile n x)) then north else east

theorem tile_near (n : ℕ) (v : Near x y) : Near (tile n x) (tile n y) := by
  simp only [Near,tile] at *
  omega

theorem start_at (h : code m n G S x=start) :
    x.1 ≤ m ∧ (x.2=0 ∨ FromBase m n G (tile n x)) := by
  unfold code at h
  split_ifs at h
  simp_all

theorem north_at (h : code m n G S x=north) :
    x.1 ≤ m ∧ ¬(x.2=0 ∨ FromBase m n G (tile n x)) ∧
      (x.1=0 ∨ (¬ G (tile n x) ∧ S (tile n x))) := by
  unfold code at h
  split_ifs at h
  simp_all

theorem east_at (e : x.1 ≤ m) (h : code m n G S x=east) :
    ¬(x.2=0 ∨ FromBase m n G (tile n x)) ∧
      ¬(x.1=0 ∨ (¬ G (tile n x) ∧ S (tile n x))) := by
  unfold code at h
  rw [if_neg e.not_gt] at h
  split_ifs at h
  simp_all

theorem front_bad (e : y.1 ≤ m) (a : code m n G S x=start) (v : Near x y)
    (b : ¬(y.2=0 ∨ FromBase m n G (tile n y))) : ¬G (tile n y) := by
  intro h
  have l : Land m n G (tile n y) := ⟨⟨e,min_le_right _ _⟩,h⟩
  apply b
  right
  refine ⟨l,?_⟩
  rcases (start_at a).2 with r|⟨o,z,t,w,u⟩
  · refine ⟨tile n y,l,?_,fun _ g _ => g⟩
    simp only [Near,tile] at *
    omega
  exact ⟨z,t,w,fun P g k => k _ _ o l (tile_near _ v) (u P g k)⟩

#print axioms front_bad

end
end ThreeCubesResearch.LG
