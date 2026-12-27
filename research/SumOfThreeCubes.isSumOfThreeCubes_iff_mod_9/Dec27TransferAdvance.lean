import Dec27TransferPath
import Dec27TransferNear

/-! One conjugation has a small step and a uniform signed transverse displacement. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {c T N : ℤ} {X Y : Eis}

def gap (X : Eis) := X.re-X.im

theorem Edge.diff (ht : 1≤T) (h : Edge (8*T+1) X Y) :
    T^2*(ell Y-ell X)^2≤X.norm := by
  obtain ⟨V,A,⟨hi,he,_⟩,rfl,rfl⟩ := h
  apply le_of_mul_le_mul_left _ (show 0<12*V.im^2 by positivity)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (narrow_bound ht hi he) (sq_nonneg _)).trans (diff_le V A)

theorem advance_aux {q v a d : ℤ} (hq : 0<q) (hv : 0<v) (bound : q≤6*c*v)
    (ha : 0<a) (eq : q*d=v*a) : a≤6*c*d := by
  have hd := pos_of_mul_pos_right (show 0<q*d by rw [eq];exact mul_pos hv ha) hq.le
  apply le_of_mul_le_mul_left _ hv
  rw [←eq]
  linarith [mul_le_mul_of_nonneg_right bound hd.le]

theorem Edge.advance (hc : 1≤c) (h : Edge c X Y) (hx : 0<ell X) (hy : 0<ell Y) :
    ell X≤6*c*(gap Y-gap X) := by
  obtain ⟨V,A,⟨hi,lo,up⟩,rfl,rfl⟩ := h
  refine (le_add_of_nonneg_right hy.le).trans
    (advance_aux (q:=2*V.re-V.im) (by nlinarith) hi (by linarith) (add_pos hx hy) ?_)
  simp only [gap,ell,re_mul,im_mul,re_star,im_star]
  ring

theorem gap_bound (X : Eis) : gap X^2 ≤ 4*X.norm := by
  rw [norm_formula,gap]
  nlinarith [sq_nonneg (X.re-X.im)]

theorem Edge.positive (ht : 1≤T) (h : Edge (8*T+1) X Y) (hx : 0<ell X)
    (hl : X.norm < T^2*ell X^2) : 0<ell Y := by
  have e := lt_of_mul_lt_mul_left ((h.diff ht).trans_lt hl) (sq_nonneg T)
  have q := sq_lt_sq.mp e
  rw [abs_of_pos hx] at q
  have := (abs_lt.mp q).1
  omega

#print axioms Edge.positive
#print axioms Edge.advance

end ThreeCubesResearch.ResidualTransfer
