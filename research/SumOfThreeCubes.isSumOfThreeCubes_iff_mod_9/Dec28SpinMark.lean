import Dec28SpinRead

/-! The two real coefficients and an integral congruence at the given level. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra

theorem w_ne_zero : w ≠ 0 := by
  intro e
  have h := w_three
  rw [e,zero_pow (by decide)] at h
  exact zero_ne_one h

theorem read_eval {n d r s t : ℤ} {B : Vec Eis}
    (h : layout n B * bar (layout n B) =
      (d:Eis)^2 • evalQ r s t (embed (shift n))) :
    R n B = ⟨d^2*r,d^2*s,d^2*t⟩ := by
  obtain ⟨e0,e1,e2⟩ := layout_product n B
  rw [h] at e0 e1 e2
  simp [evalQ,shift,embed,mul_apply,Fin.sum_univ_three,smul_eq_mul,one_apply] at e0 e1 e2
  apply Vec.ext
  · apply Int.cast_injective (α:=Eis)
    simpa using e0.symm
  · apply Int.cast_injective (α:=Eis)
    apply mul_left_cancel₀ (pow_ne_zero 2 w_ne_zero)
    push_cast
    convert e1.symm using 1
    ring
  · apply Int.cast_injective (α:=Eis)
    apply mul_left_cancel₀ w_ne_zero
    push_cast
    convert e2.symm using 1
    ring

def A : EM := !![0,w,-w; -1-w,0,-2; w+1,1,0]

theorem split_W (x y z : ℤ) :
    W x y z = A*embed (M x y z) - ell x y z • (1 : EM) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply QuadraticAlgebra.ext <;>
    simp only [Matrix.sub_apply, mul_apply, Fin.sum_univ_three] <;>
    simp [A, W, w, M, ell, embed, smul_eq_mul, one_apply]
    <;> ring

theorem read_mark {x y z n : ℤ} {T : EM} {B : Vec Eis}
    (he : embed (M x y z)*T=T*embed (shift n))
    (hb : move T (W x y z) = layout n B) :
    (n:Eis) ∣ B.r+T.det*(w*ell x y z) := by
  have h : layout n B = move T A * embed (shift n) - (T.det*ell x y z) • (1:EM) := by
    rw [← hb,split_W,move,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,adjugate_mul,smul_smul,_root_.mul_comm (ell x y z) T.det,
      move]
    simp only [Matrix.mul_assoc, he]
  have e := congrFun (congrFun h 2) 2
  simp [layout, embed, shift, mul_apply, Fin.sum_univ_three, smul_eq_mul] at e
  refine ⟨w*move T A 2 0,?_⟩
  linear_combination w*e - B.r*w_three

end ThreeCubesResearch.Spin
