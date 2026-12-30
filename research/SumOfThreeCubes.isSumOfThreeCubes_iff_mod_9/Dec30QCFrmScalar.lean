import Dec30QCFrmBase

/-! The imaginary coordinate measures the exact cubic error including at ramified levels. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


theorem project (n k c r z s : ℤ) (d : Eis) (G : Vec Eis) :
    (star d*(c*N (n:Eis) G-star W*d*offset k c r z s)).im=c*aim n k d r G := by
  have e : star d*(c*N (n:Eis) G-star W*d*offset k c r z s)=
      c*(star d*N (n:Eis) G)-(d.norm:Eis)*(star W*offset k c r z s) := by
    rw [NormGrid.norm_eis]
    ring
  rw [e,im_sub,im_mul (Int.cast _),im_mul (Int.cast _)]
  simp [W,offset,beta,aim,im_mul,star_mk]
  ring

theorem Frame.scalar (k : ℤ) (h : Frame n c d r z A B E G) :
    3*c^2*N n A*(beta r z).norm*aim n k d r G=
      d.norm*r*error n k c r z (N n A) := by
  have m : ((3*c*N n A*(beta r z).norm:ℤ):Eis)*
      (star d*(c*N (n:Eis) G-star W*d*offset k c r z (N n A)))=
      ((d.norm*error n k c r z (N n A):ℤ):Eis)*(W*star (beta r z)) := by
    rw [Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,
      NormGrid.norm_eis,NormGrid.norm_eis]
    linear_combination star d*star (beta r z)*h.residual k
  have t := congrArg im m
  rw [im_mul (Int.cast _),im_mul (Int.cast _),project] at t
  simp [beta,W,im_mul,star_mk] at t
  unfold beta
  linear_combination t

theorem Frame.decode (h : Frame n c d r z A B E G) (hr : r ≠ 0)
    (m : aim n k d r G=0) :
    ∃ y : ℤ, N n A=c*(y+z) ∧ form k r y z=n := by
  have b := h.scalar k
  rw [m,mul_zero] at b
  exact Piv.clear h.hc ((mul_eq_zero.mp b.symm).resolve_left
    (mul_ne_zero (EisensteinResidual.norm_pos h.hd).ne' hr))

#print axioms project
#print axioms Frame.scalar
#print axioms Frame.decode

end Frm

end ThreeCubesResearch.QC
