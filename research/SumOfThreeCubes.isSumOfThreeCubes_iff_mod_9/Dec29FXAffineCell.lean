import Dec29FXRigidScale

/-! A rank-three affine cell forces a large affine and linear minimum. -/
namespace ThreeCubesResearch.FX.Affine
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

variable {L : Set Vec} {v x y z a b c d : Vec} {R B : ℤ}

theorem cramer (x y z v : Vec) (i : Fin 3) :
    v i * det x y z = x i * det v y z + y i * det v z x + z i * det v x y := by
  fin_cases i <;> simp [det,dot,cross] <;> ring

theorem three_minimum (div : ∀ u ∈ L, ∀ w ∈ L, ∀ t ∈ L, B ∣ det u w t)
    (mx : x ∈ L) (my : y ∈ L) (mz : z ∈ L)
    (sx : sz x ≤ R) (sy : sz y ≤ R) (sz' : sz z ≤ R)
    (rank : det x y z ≠ 0) (mv : v ∈ L) (nv : v ≠ 0) :
    B ≤ 6 * R^2 * sz v := by
  by_contra! small
  have hr := (sz_nonneg x).trans sx
  have hv := sz_nonneg v
  have vanish (u w : Vec) (mu : u ∈ L) (mw : w ∈ L)
      (hu : sz u ≤ R) (hw : sz w ≤ R) : det v u w = 0 := by
    by_contra ne
    apply (not_le.mpr small)
    calc
      _ ≤ |det v u w| := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr (div v mv u mu w mw))
      _ ≤ 6 * sz v * sz u * sz w := det_sz v u w
      _ ≤ 6 * sz v * R * R := by gcongr; exact sz_nonneg _
      _ = _ := by ring
  obtain ⟨i,hi⟩ := exists_coord nv
  apply mul_ne_zero hi rank
  rw [cramer,vanish y z my mz sy sz',vanish z x mz mx sz' sx,vanish x y mx my sx sy]
  simp

theorem rank_cell (div : ∀ u ∈ L, ∀ w ∈ L, ∀ t ∈ L, B ∣ det u w t)
    (mb : b-a ∈ L) (mc : c-a ∈ L) (md : d-a ∈ L)
    (sa : sz a ≤ R) (sb : sz b ≤ R) (sc : sz c ≤ R) (sd : sz d ≤ R)
    (rank : det (b-a) (c-a) (d-a) ≠ 0) :
    (∀ v ∈ L, v ≠ 0 → B ≤ 24 * R^2 * sz v) ∧
      B ≤ 48 * R^2 * max (sz a) (sz b) := by
  have low (v : Vec) (mv : v ∈ L) (nv : v ≠ 0) : B ≤ 24 * R^2 * sz v := by
    rw [show 24 * R^2 = 6 * (2*R)^2 by ring]
    exact three_minimum div mb mc md (by linarith [sub_sz b a]) (by linarith [sub_sz c a])
      (by linarith [sub_sz d a]) rank mv nv
  refine ⟨low,?_⟩
  have nz : b-a ≠ 0 := by
    intro e
    apply rank
    rw [e]
    simp [det,dot,cross]
  apply (low _ mb nz).trans
  rw [show 48*R^2*max (sz a) (sz b) = 24*R^2*(2*max (sz a) (sz b)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [sub_sz b a,le_max_left (sz a) (sz b),le_max_right (sz a) (sz b)]

#print axioms cramer
#print axioms three_minimum
#print axioms rank_cell
end ThreeCubesResearch.FX.Affine
