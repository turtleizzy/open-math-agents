import Dec30QCPivIff

/-! Normalization in which the last scalar is the imaginary coordinate of a cubic norm. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


def twist (c : ℤ) (d : Eis) := 3*star W*c^2*d^2

def dilate (c : ℤ) (d : Eis) : Eis := 3*c^2*d

structure Frame (n c : ℤ) (d : Eis) (r z : ℤ) (A B : Vec ℤ) (E G : Vec Eis) : Prop where
  hc : c ≠ 0
  hd : d ≠ 0
  base : mul n A B=sc c (thetaSub r)
  mix : mul (n:Eis) E G=sc d (Proj.rotated n A B)
  col : N (n:Eis) E=twist c d*beta r z

def aim (n k : ℤ) (d : Eis) (r : ℤ) (G : Vec Eis) : ℤ :=
  (star d*N (n:Eis) G).im+d.norm*(1-k)*r

theorem twist_ne (hc : c ≠ 0) (hd : d ≠ 0) : twist c d ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Zne)
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr hc))) (pow_ne_zero 2 hd)

theorem Frame.factors (h : Frame n c d r z A B E G) :
    Factors n c (twist c d) r z A B E (sc (dilate c d) G) := by
  refine ⟨h.base,?_,h.col⟩
  rw [sc_mul,h.mix,sc_sc]
  congr 1
  unfold twist dilate
  linear_combination -3*(c:Eis)^2*d^2*Wnorm

theorem Frame.residual (k : ℤ) (h : Frame n c d r z A B E G) :
    3*c*((N n A:ℤ):Eis)*beta r z*(c*N (n:Eis) G-star W*d*offset k c r z (N n A))=
      W*d*(error n k c r z (N n A):Eis) := by
  have v := h.factors.residual k (twist_ne h.hc h.hd)
  rw [norm_sc,gain,twist,dilate,
    show (3*star W*c^2*d^2)^2=9*W*c^4*d^4 by
      linear_combination 9*(c:Eis)^4*d^4*Z2,
    show 3*W*c*(9*W*c^4*d^4)=27*star W*c^5*d^4 by
      linear_combination 27*(c:Eis)^5*d^4*W2] at v
  have nc : (c:Eis) ≠ 0 := Int.cast_ne_zero.mpr h.hc
  apply mul_left_cancel₀ (show 9*(c:Eis)^4*d^3 ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nc)) (pow_ne_zero _ h.hd))
  linear_combination v

#print axioms Frame.factors
#print axioms Frame.residual

end Frm

end ThreeCubesResearch.QC
