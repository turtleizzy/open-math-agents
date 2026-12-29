import Dec29BlockCenter

/-! A short interval of steps already spans the displacement to the center. -/
namespace ThreeCubesResearch.Block

open Stride
variable {s : Path} {n D : ℤ} {I J j : ℕ} {A a b : Vec}

def LocalSpan (s : Path) (j : ℕ) (W : Vec) : Prop :=
  ∀ a b, Width j a → Width j b →
    (∀ t, j≤ t → t< 32*j → det a b (s.step t)=0) → det a b W=0

theorem Center.span (c : Center s n D A I) (w : Ready s n J)
    (hi : I ≤ j) (hj : J ≤ j) (ha : Width j A) (hd : Bits j D) :
    LocalSpan s j (residual s A D j) := by
  have big := w.large
  intro a b ua ub z
  have eq : det a b (residual s A D j)=det a b (residual s A D (32*j)) := by
    have f (k : ℕ) : det a b (residual s A D k) = det a b A-D*det a b (s.T k) := by
      simp [det,residual,dot];ring
    rw [f,f,s.in_plane (show j≤32*j by omega) z]
  have ht : Width (6*j) (residual s A D j) :=
    (ha.sub ((w.size _ hj).smul hd)).mono (by omega)
  apply ((ua.mono (show j≤6*j by omega)).det (ub.mono (by omega)) ht).zero (m:=24*j) _ (by omega)
  rw [eq]
  have l := c.close (24*j) (32*j) (by omega)
  exact (((l 0).mul_left _).add ((l 1).mul_left _)).add ((l 2).mul_left _)

theorem LocalSpan.parallel {W : Vec} (q : LocalSpan s j W) (u : Width j a)
    (p : ∀ t, j≤ t → t<32*j → cross (s.step t) a=0) : cross a W=0 := by
  let e (i : Fin 3) : Vec := fun k => if i=k then 1 else 0
  have d (i : Fin 3) : det a W (e i)=0 := by
    rw [det_rotate,det_rotate]
    apply q _ _ _ u (fun t l h => det_dependent (p _ l h) _)
    intro k
    unfold Bits e
    split
    · rw [abs_one];exact one_le_pow₀ (by decide)
    · rw [abs_zero];positivity
  ext i
  have t := d i
  unfold det dot e at t
  fin_cases i <;> simpa using t

#print axioms Center.span
#print axioms LocalSpan.parallel

end ThreeCubesResearch.Block
