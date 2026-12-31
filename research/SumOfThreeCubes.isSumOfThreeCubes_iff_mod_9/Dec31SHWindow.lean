import Dec31SHAxes

/-! When both heights are small compared with three halves powers, two rational projections agree across the tested multiples. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


structure Small (T : ℕ → Vec) (q L : ℕ) (A B : Vec) (δ : ℤ) : Prop where
  pos : 0 < q
  room : ∀ h : ℕ, 0 < h → h ≤ L →
    18*((q.sqrt:ℤ)*cost δ A B)*max (sz (T q)) (sz (T (q*h))) < (q:ℤ)^2

theorem Small.test (d : Small T q L A B δ) (row : Row n T)
    (u : Seven.parallel q V (T q)) (z : sz V ≤ (q.sqrt:ℤ)*cost δ A B)
    (v : 0 < h) (l : h ≤ L) :
    dot V (T (q*h))=dot V (T q) := by
  apply Seven.freeze row d.pos v u (le_max_left _ (sz (T (q*h)))) (le_max_right _ _)
  have m : 0 ≤ max (sz (T q)) (sz (T (q*h))) := (sz_nonneg _).trans (le_max_left _ _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z
    (by decide)) m) (d.room _ v l)

theorem Small.compare (d : Small T q L A B δ) (row : Row n T) (f : Anisotropic δ)
    (u : Seven.parallel q (A+t • B) (T q)) (z : (q:ℤ) ∣ t^2-δ)
    (v : 0 < h) (l : h ≤ L) :
    dot A (T (q*h))=dot A (T q) ∧ dot B (T (q*h))=dot B (T q) := by
  obtain ⟨a,b,m,x,y,w⟩ := QuadLift.short q d.pos t
  have g := cost_bounds (δ:=δ) (A:=A) (B:=B) x y
  exact invert (f _ _ m) (d.test row (move u w) g.1 v l)
    (d.test row (move u (QuadLift.rotate z w)) g.2 v l)

theorem Small.read (d : Small T q L A B δ) (row : Row n T) (f : Anisotropic δ)
    (u : Seven.parallel q (A+t • B) (T q)) (z : (q:ℤ) ∣ t^2-δ)
    (c : V=A ∨ V=B) : LG.Reads T q V L := by
  intro h r l
  have g := d.compare row f u z r l
  have k : dot V (T (q*h))=dot V (T q) := by
    rcases c with rfl|rfl
    exact g.1
    exact g.2
  rw [←k]
  exact LG.dot_change row V (dvd_mul_left h q) (mul_pos d.pos r)

#print axioms Small.read

end
end ThreeCubesResearch.Shared
