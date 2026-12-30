import Dec30QCDrawLeast

/-! The tangent lattice leaves every plane inside a box of the transference size. -/
namespace ThreeCubesResearch.QC

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

namespace Draw

variable {q : ℕ} {a b D H L : ℤ} {u v n : Vec}

theorem box_cross ( _h : 0 ≤ H) (x : Grid H) (u : Vec) (j : Fin 3) :
    0 ≤ cross u (point x) j + 2*H*sz u ∧ cross u (point x) j + 2*H*sz u ≤ 4*H*sz u := by
  have s : sz (point x) ≤ H := bound fun i => by
    have := box x i
    rw [abs_of_nonneg this.1]
    exact this.2
  have t := (coord _ j).trans (cross_sz u (point x))
  rw [abs_le] at t
  constructor <;> linarith [mul_le_mul_of_nonneg_left s (sz_nonneg u),
    mul_nonneg _h (sz_nonneg u)]

theorem escape_grid {q : ℤ} (h : 0 < H) (l : 0 < L) (p : 0 < q)
    (d : 0 < D) (enough : 16*q ≤ H*D)
    (lo : D^2 ≤ 16*q*L) (hi : L ≤ H) :
    q * slice H L * slice (4*H*L) D < (H+1)^3 := by
  have j : D ≤ H*L := by
    apply le_of_mul_le_mul_right _ d
    linarith [mul_le_mul_of_nonneg_right enough l.le]
  have k : slice H L * L ≤ 2*H := by linarith [slice_le (H:=H) l]
  have o : slice (4*H*L) D * D ≤ 5*H*L := by linarith [slice_le (H:=4*H*L) d]
  have t := mul_le_mul k o
    (mul_nonneg (slice_pos (by positivity) d).le d.le) (by positivity)
  apply lt_of_mul_lt_mul_right _ (mul_pos l d).le
  have ee := mul_le_mul_of_nonneg_right enough (show 0 ≤ H^2*L by positivity)
  linarith [mul_le_mul_of_nonneg_left t p.le,
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (show H < H+1 by omega) h.le
      (by decide : (3:ℕ) ≠ 0)) (mul_pos l d),
    show 0 < q*H^2*L by positivity]

theorem escape (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (wide : Wide q a b D) (hn : n ≠ 0) :
    ∃ v, ortho q a b v ∧ sz v ≤ H ∧ dot n v ≠ 0 := by
  have p : (0:ℤ) < q := by omega
  have big : (q:ℤ) < (H+1)^3 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (q:ℤ))
    linarith [pow_le_pow_left₀ (by positivity) enough 3,
      mul_le_mul_of_nonneg_left small (show 0 ≤ H^3 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le
        (show H ≤ H+1 by omega) 3) (sq_nonneg (q:ℤ)),
      show 0 < (q:ℤ)^3 by positivity]
  obtain ⟨u,l⟩ := least_exists hq a b
  have hi := smallest_upper hq l h.le big
  by_cases z : dot n u = 0
  swap
  · exact ⟨u,l.1,hi,z⟩
  have su := sz_pos l.2.1
  have lo := smallest_lower hq l d small wide
  obtain ⟨i,ei⟩ := max_coord u
  obtain ⟨j,ej⟩ := max_coord n
  let F (x : Grid H) := slot _ d (box_cross h.le x u j).1 (box_cross h.le x u j).2
  have room := escape_grid h su p d enough lo hi
  have nz : 0 ≤ slice (4*H*sz u) D := (slice_pos (by positivity) d).le
  obtain ⟨x,y,ne,o,sm,e,f⟩ := collide hq a b h.le su i F
    (by simpa only [Fintype.card_fin,Int.toNat_of_nonneg nz] using room)
  let v := point x - point y
  refine ⟨v,o,sm,?_⟩
  intro t
  have m : cross n (cross u v) = 0 := by rw [cross_identity,t,z,zero_smul,zero_smul,sub_self]
  have high := (wide _ (cross_mem l.1 o) (l.indep o ne ei e)).trans (same_max m hn ej)
  have low := nearby d (box_cross h.le x u j).1 (box_cross h.le x u j).2
    (box_cross h.le y u j).1 (box_cross h.le y u j).2 f
  have eq : cross u v = cross u (point x) - cross u (point y) := by
    ext i
    fin_cases i <;> simp [v,cross] <;> ring
  rw [show cross u (point x) j + 2*H*sz u - (cross u (point y) j + 2*H*sz u) =
    cross u v j by rw [eq, Pi.sub_apply]; ring] at low
  exact low.not_ge high

#print axioms escape

end Draw

end ThreeCubesResearch.QC
