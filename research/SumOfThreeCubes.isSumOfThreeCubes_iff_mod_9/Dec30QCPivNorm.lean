import Dec30QCPivBase

/-! The remaining error appears as a single Eisenstein norm discrepancy. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


def strip (c r s : ℤ) : Vec Eis := ⟨beta (c*r) s,-W*c,0⟩

theorem Factors.product (h : Factors n c q r z A B E H) :
    mul (n:Eis) (turn A) (mul (n:Eis) E H)=sc q (strip c r (N n A)) := by
  rw [h.mix,sc_mul,Proj.rotated,mul_delta,mul_adj',sc_mul,←turn_mul,h.base,
    turn_sc,norm_turn]
  apply Vec.ext <;> simp only [delta,sc,turn,thetaSub,scalar,strip,beta_eq,
    Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_zero]
  · linear_combination q*c*(r:Eis)*Wnorm
  · linear_combination -q*(c:Eis)*W*Wnorm
  · ring

theorem Factors.norm (hq : q ≠ 0) (h : Factors n c q r z A B E H) :
    ((N n A:ℤ):Eis)*beta r z*N (n:Eis) H=q^2*(beta (c*r) (N n A)^3-(c:Eis)^3*n) := by
  have m := congrArg (N (n:Eis)) h.product
  rw [NormGrid.norm_mul,NormGrid.norm_mul,h.col,norm_turn,norm_sc] at m
  have u : N (n:Eis) (strip c r (N n A))=beta (c*r) (N n A)^3-(c:Eis)^3*n := by
    simp only [strip,N]
    linear_combination -(n:Eis)*c^3*W3
  rw [u] at m
  apply mul_left_cancel₀ hq
  linear_combination m

theorem split (n k c r z s : ℤ) :
    beta (c*r) s ^ 3-(c:Eis)^3*n=(error n k c r z s:Eis)+
      (s:Eis)*beta r z*(3*W*c)*offset k c r z s := by
  simp only [error,norm_formula,beta,offset]
  apply QuadraticAlgebra.ext <;> simp [W,pow_succ,re_mul,im_mul] <;> ring

theorem Factors.residual (k : ℤ) (hq : q ≠ 0) (h : Factors n c q r z A B E H) :
    ((N n A:ℤ):Eis)*beta r z*(N (n:Eis) H-gain c q*offset k c r z (N n A))=
      q^2*(error n k c r z (N n A):Eis) := by
  have m := h.norm hq
  rw [split n k] at m
  unfold gain
  linear_combination m

#print axioms Factors.product
#print axioms Factors.norm
#print axioms split
#print axioms Factors.residual

end Piv

end ThreeCubesResearch.QC
