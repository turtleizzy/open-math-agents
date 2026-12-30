import Dec30QCFrmBase

/-! Reflection of the nodal cubic preserving the Eisenstein quadratic form. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


def apex (r y z : ℤ) : Eis := (y:Eis)+z+W*r

theorem apex₁ (r y z : ℤ) :
    W*(-r:Eis)+apex r y z=((y+z:ℤ):Eis) := by
  unfold apex
  rw [Int.cast_add]
  ring

theorem apex₂ (r y z : ℤ) :
    star W*r+apex r y z=((y+(z-r):ℤ):Eis) := by
  unfold apex
  rw [Int.cast_add,Int.cast_sub]
  linear_combination (r:Eis)*Wtrace

theorem apex₃ (r y z : ℤ) :
    star W*r+W*(-r:Eis)+apex r y z=star W*r+y+z := by
  unfold apex
  ring

theorem mirror (r y z : ℤ) : form 1 (-r) y (z-r)=form 1 r y z := by
  simp only [form,norm_formula,beta]
  ring

theorem residual (he : form 1 r y z=n) :
    (star W*r)^3+(W*(-r:Eis))^3+(apex r y z)^3-n =
      (W*(-r:Eis)+apex r y z)*(star W*r+apex r y z)*(3*(apex r y z-y)) := by
  rw [apex₁,apex₂,←he]
  simp only [form,norm_formula,beta,apex]
  apply QuadraticAlgebra.ext <;> simp [W,pow_succ,re_mul,im_mul,star_mk] <;> ring

theorem reverse_norm (n : ℤ) (A : Vec ℤ) :
    N (n:Eis) (conj (turn A))=((N n A:ℤ):Eis) := by
  rw [NormGrid.norm_conj,norm_turn,star_intCast]

theorem reverse_eval (r : ℤ) (A : Vec ℤ) :
    ev (W*(-r:Eis)) (conj (turn A))=((ev (-r) A:ℤ):Eis) := by
  have eq (t : Eis) : ev t (conj (turn A))=star (ev (star t) (turn A)) := by
    simp only [ev,conj,star_add,star_mul,star_pow,star_star]
    ring
  rw [eq,star_mul,star_neg,star_intCast,←Int.cast_neg,_root_.mul_comm _ (star W),ev_turn,
    star_intCast]

#print axioms mirror
#print axioms residual
#print axioms reverse_norm
#print axioms reverse_eval

end Frm

end ThreeCubesResearch.QC
