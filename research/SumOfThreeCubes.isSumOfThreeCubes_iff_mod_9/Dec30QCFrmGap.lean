import Dec30QCFrmScalar

/-! A divisibility gap for the remaining scalar before imposing any test. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


theorem direction {U : Eis} (r z : ℤ) :
    (star W*beta r z*U).im=z*U.im-r*U.re := by
  simp [beta,W,im_mul,star_mk]
  ring

theorem Frame.divides (h : Frame n c d r z A B E G) (hs : N n A ≠ 0) (k : ℤ) :
    r ∣ c*(Int.gcd r z:ℤ)*aim n k d r G := by
  let U := star d*(c*N (n:Eis) G-star W*d*offset k c r z (N n A))
  have e : ((3*c*N n A:ℤ):Eis)*(star W*beta r z*U)=
      ((d.norm*error n k c r z (N n A):ℤ):Eis) := by
    rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_mul,NormGrid.norm_eis]
    dsimp only [U]
    linear_combination star W*star d*h.residual k +
      (d:Eis)*star d*(error n k c r z (N n A):Eis)*Wnorm
  have l : z*U.im-r*U.re=0 := by
    have p := congrArg im e
    rw [im_mul (Int.cast _),direction] at p
    simp only [im_intCast,re_intCast,Int.cast_id,zero_mul,mul_zero,add_zero] at p
    exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero (mul_ne_zero (by decide) h.hc) hs)
  have u : U.im=c*aim n k d r G := project ..
  rw [u] at l
  rw [Int.gcd_eq_gcd_ab]
  refine ⟨c*Int.gcdA r z*aim n k d r G+Int.gcdB r z*U.re,?_⟩
  linear_combination Int.gcdB r z*l

theorem Frame.gap (h : Frame n c d r z A B E G) (hs : N n A ≠ 0)
    (small : |c*(Int.gcd r z:ℤ)*aim n k d r G| < |r|) :
    ∃ y : ℤ, N n A=c*(y+z) ∧ form k r y z=n := by
  have hr : r ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt small)
  have hg : (Int.gcd r z:ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left z hr).ne'
  apply h.decode hr
  by_contra bad
  have hu := abs_pos.mpr (mul_ne_zero (mul_ne_zero h.hc hg) bad)
  exact small.not_ge (Int.le_of_dvd hu ((abs_dvd ..).mpr ((dvd_abs ..).mpr (h.divides hs k))))

#print axioms Frame.divides
#print axioms Frame.gap

end Frm

end ThreeCubesResearch.QC
