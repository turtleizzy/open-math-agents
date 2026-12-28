import Dec28CycloEstimate

/-! Comparing the squared root parameter directly with the square of the pair sum. -/
namespace ThreeCubesResearch.CycloGap

def scale (B D : ℤ) := 8*B*(1+|D|^3)

variable {P D A G i n l N p r W x K t B : ℤ}

theorem scale_pos (h : 1≤B) (D : ℤ) : 6≤scale B D := by
  unfold scale
  have hd : (0:ℤ)≤|D|^3 := by positivity
  nlinarith

theorem Row.compare (s : Seed P D A G n l)
    (h : Row P D A G i n l N p r W x K t) (b : Envelope P D A G i n l B)
    (hr : 1≤r) (hp : 2*|P|≤|p|) (hg : 2*r≤|p|) (hl : 6*B≤|p|) :
    p^2≤scale B D*r*t^2 ∧ r*t^2≤scale B D*p^2 := by
  have hB := b.pos
  have pp : 0 < |p| := by omega
  obtain ⟨d,g⟩ := shift_size h.quad s.D0 hr hp
  obtain ⟨u,v⟩ := h.estimate s b hr hp hg hl
  have t3 : |p|^3=|p| *p^2 := by rw [show 3=1+2 by decide,pow_add,pow_one,sq_abs]
  have a := scale_pos hB D
  constructor
  · apply le_of_mul_le_mul_left _ pp
    calc
      _ = |p|^3 := t3.symm
      _ ≤ _ := d
      _ ≤ 2*r*(3*|p| *t^2) := by gcongr
      _ = |p| *(6*r*t^2) := by ring
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_left _ pp
  calc
    _ = r*(|p| *t^2) := by ring
    _ ≤ r*(8*B*|E P D p W|) := by gcongr
    _ = 8*B*(r*|E P D p W|) := by ring
    _ ≤ 8*B*((1+|D|^3)*|p|^3) := by gcongr
    _ = _ := by rw [t3];unfold scale;ring

#print axioms Row.compare

end ThreeCubesResearch.CycloGap
