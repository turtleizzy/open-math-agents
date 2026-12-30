import Dec30QCDrawGrid

/-! A lower bound in the tangent lattice from projective separation. -/
namespace ThreeCubesResearch.QC

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

namespace Draw

variable {q : ℕ} {a b D H L : ℤ} {u v n : Vec}

theorem smallest_upper (hq : 0 < q) (l : Least q a b u)
    (h : 0 ≤ H) (big : (q:ℤ) < (H+1)^3) : sz u ≤ H := by
  have s : slice H (H+1)=1 := by
    simp [slice, Int.ediv_eq_zero_of_lt h (by omega : H < H+1)]
  obtain ⟨x,y,ne,mem,sm,_⟩ := collide hq a b h
    (by omega : 0 < H+1) 0 (fun _ => ()) (by simpa [s] using big)
  exact (l.2.2 _ mem ne).trans sm

theorem least_grid {q : ℤ} (h : 0 ≤ H) (l : 0 < L) (p : 0 < q)
    (d : 0 < D) (small : D^3 ≤ q^2)
    (top : D ≤ 2*L*(H+1)) (big : 16*q*L < D^2) :
    q * slice H L < (H+1)^3 := by
  have hl : L ≤ H+1 := by
    by_contra! z
    have k : D ≤ 2*L^2 := by nlinarith
    have lo := pow_lt_pow_left₀ big (by positivity) (by decide : (2:ℕ) ≠ 0)
    have t := mul_le_mul small k d.le (sq_nonneg _)
    linarith [show 0 ≤ q^2*L^2 by positivity]
  have t1 : slice H L * L ≤ 2 * (H+1) := by linarith [slice_le (H:=H) l]
  have t2 : 2*q < (H+1)^2*L := by
    refine lt_of_mul_lt_mul_right ?_ l.le
    linarith [pow_le_pow_left₀ d.le top 2, show 0 < q*L by positivity]
  apply lt_of_mul_lt_mul_right _ l.le
  linarith [mul_le_mul_of_nonneg_left t1 p.le,
    mul_lt_mul_of_pos_right t2 (show 0 < H+1 by omega)]

theorem smallest_lower (hq : 0 < q) (l : Least q a b u)
    (d : 0 < D) (small : D^3 ≤ (q:ℤ)^2)
    (wide : Wide q a b D) : D^2 ≤ 16*(q:ℤ)*sz u := by
  by_contra! big
  let H := (D-1)/(2*sz u)
  have su := sz_pos l.2.1
  have p : 0 < 2*sz u := by omega
  have h : 0 ≤ H := Int.ediv_nonneg (by omega) p.le
  have top : D ≤ 2*sz u*(H+1) := by
    unfold H
    linarith [Int.lt_ediv_add_one_mul_self (D-1) p]
  have endp : 2*sz u*H < D := by
    unfold H
    linarith [Int.ediv_mul_le (D-1) p.ne']
  have room := least_grid h su (by exact_mod_cast hq) d small top big
  obtain ⟨i,hi⟩ := max_coord u
  obtain ⟨x,y,ne,o,sm,e,_⟩ := collide hq a b h su i (fun _ => ()) (by simpa using room)
  have nz := l.indep o ne hi e
  exact endp.not_ge (((wide _ (cross_mem l.1 o) nz).trans
    (cross_sz _ _)).trans (mul_le_mul_of_nonneg_left sm p.le))

#print axioms smallest_lower
#print axioms smallest_upper

end Draw

end ThreeCubesResearch.QC
