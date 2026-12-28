import Dec29RyleyStart
import Dec28EBSecVec

/-! The two norm systems with their common first factor give a quadratic equation. -/
namespace ThreeCubesResearch.PairedNorm

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra


variable {n : ℤ} {u v w : Vec ℤ} {b : Vec Eis} {p : Point ℤ}

def times27 (p : Point ℤ) : Point ℤ := fun i => 27 * p i

structure Paired (n : ℤ) (u v w : Vec ℤ) (b : Vec Eis) (p : Point ℤ) : Prop where
  pure : Pure n u v w p
  grid : Project n (sc 3 u) b (times27 p)

theorem ProductAdj (n : ℤ) (u : Vec ℤ) :
    mul n u (adj n u) = ⟨N n u,0,0⟩ := by
  apply Vec.ext <;> simp only [mul,N,adj] <;> ring

theorem Link (h : Pure n u v w p) (e : Project n u b p) (g : S p ≠ 0) :
    plus (mul n v w) (factor n b) = adj n u := by
  apply prod_cancel (e.balance ▸ g : N n u ≠ 0)
  rw [prod_plus,h.prod,e.row,ProductAdj,e.balance]
  apply Vec.ext <;> simp only [plus,H,S] <;> ring

theorem Paired.row (h : Paired n u v w b p) :
    mul n u (factor n b) = sc 9 (H p) := by
  apply sc_inj (show (3:ℤ) ≠ 0 by decide)
  rw [← mul_sc,h.grid.row]
  apply Vec.ext <;> simp only [sc,H,times27] <;> ring

theorem Paired.link (h : Paired n u v w b p) (g : S p ≠ 0) :
    plus (sc 9 (mul n v w)) (factor n b) = sc 9 (adj n u) := by
  apply prod_cancel (show N n u ≠ 0 by rw [h.pure.first]; exact g)
  have r (d : Vec ℤ) : mul n u (sc 9 d)=sc 9 (mul n u d) := by
    rw [NormGrid.mul_comm, mul_sc, NormGrid.mul_comm n d]
  rw [prod_plus,r,h.pure.prod,h.row,r,ProductAdj,h.pure.first]
  apply Vec.ext <;> simp only [sc,plus,H] <;> ring

theorem Paired.sound (h : Paired n u v w b p) : On n p := by
  have e := h.grid.sound
  unfold On times27 at e
  unfold On
  apply mul_left_cancel₀ (show (19683:ℤ) ≠ 0 by decide)
  linear_combination e

theorem Paired.of_project (t : Pure n u v w p) (h : Project n u b p) :
    Paired n u v w (sc (put 3) b) p := by
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [factor_sc,mul_scaled,h.row]
    apply Vec.ext <;> simp only [sc,H,times27] <;> ring
  · rw [norm_sc,h.col]
    apply QuadraticAlgebra.ext <;>
      simp only [C,times27,put,re_mul,im_mul,pow_succ,pow_zero,re_one,im_one] <;> ring
  rw [norm_sc,h.balance]
  simp only [S,times27]
  ring

theorem paired_start (n r : ℤ) :
    Paired n (A n r) (V n r) (W n r) (sc (put 3) (B n r)) (P n r) :=
  Paired.of_project (pure_start n r) (start n r)

#print axioms Link
#print axioms Paired.link
#print axioms Paired.sound
#print axioms paired_start

end ThreeCubesResearch.PairedNorm
