import Dec28SpinFrame

/-! A uniformly bounded index for every integral triple on every noncube level. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

theorem compress {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    {V T : Mat} (he : V*T=T*shift n) (hd : T.det ≠ 0) :
    ∃ u : Col, (frame V u).det ≠ 0 ∧ |(frame V u).det| ≤ 4*|n| := by
  have hn0 : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  obtain ⟨u,hv,hu⟩ := small_adjugate hd hn0
  have hi := index_eq he hd u
  rw [shift_det] at hi
  refine ⟨u,?_,?_⟩
  · intro h
    exact nonzero_norm hn hv (by rw [← hi,h,mul_zero])
  · rw [← hi, abs_mul, abs_of_nonneg (sq_nonneg _),_root_.mul_comm (T.det^2)] at hu
    exact le_of_mul_le_mul_right hu (sq_pos_of_ne_zero hd)

private theorem cyclic_ne {x y z n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    (h : x^3+y^3+z^3=n) :
    (cyclic (M x y z)).det ≠ 0 := by
  rw [cyclic_det,D]
  apply mul_ne_zero
  · intro e
    apply hn
    refine ⟨y,?_⟩
    rw [← h,show x = -z by omega]
    ring
  · intro e
    have ex : x=0 := by nlinarith [sq_nonneg (x-y),sq_nonneg y]
    have ey : y=0 := by nlinarith
    exact hn ⟨z,by simpa [ex,ey] using h⟩

theorem small_frame {x y z n : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    (h : x^3+y^3+z^3=n) :
    ∃ T : Mat, M x y z * T = T * shift n ∧ T.det ≠ 0 ∧ |T.det| ≤ 4*|n| := by
  have hv : M x y z ^ 3 = n • (1 : Mat) := by rw [cube,h]
  let e : Col := ![0,1,0]
  have hc : frame (M x y z) e = cyclic (M x y z) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame,cyclic,e,mul_apply,Fin.sum_univ_three,mulVec,dotProduct]
  have hd : (frame (M x y z) e).det ≠ 0 := hc.symm ▸ cyclic_ne hn h
  obtain ⟨u,hu⟩ := compress hn (intertwine hv e) hd
  exact ⟨_,intertwine hv u,hu⟩

#print axioms small_frame

end ThreeCubesResearch.Spin
