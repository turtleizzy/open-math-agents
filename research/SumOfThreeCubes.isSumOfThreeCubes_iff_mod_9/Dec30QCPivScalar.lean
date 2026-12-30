import Dec30QCPivNorm

/-! A real linear functional reads the full deformed level discrepancy. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


theorem weight (c r z : ℤ) (q : Eis) :
    (star (beta r z)*star (gain c q)*q^2).re = -3*c*q.norm^2*r := by
  have b : star (beta r z)*star (gain c q)*q^2 =
      ((3*c*q.norm^2:ℤ):Eis)*(star (beta r z)*star W) := by
    simp only [gain,star_mul,star_pow,star_intCast,star_ofNat,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,NormGrid.norm_eis]
    ring
  rw [b,re_mul,re_intCast,im_intCast]
  simp [beta,W,star_mk]

theorem linear (n k c r z s : ℤ) (q : Eis) (H : Vec Eis) :
    (star (gain c q)*(N (n:Eis) H-gain c q*offset k c r z s)).re=test n k c q r H := by
  rw [mul_sub,←_root_.mul_assoc (star _),_root_.mul_comm (star (gain c q)) (gain c q),
    ←NormGrid.norm_eis,re_sub,test]
  simp [offset,beta,re_mul]

theorem Factors.scalar (k : ℤ) (hq : q ≠ 0) (h : Factors n c q r z A B E H) :
    N n A*(beta r z).norm*test n k c q r H=
      -3*c*q.norm^2*r*error n k c r z (N n A) := by
  have m : ((N n A*(beta r z).norm:ℤ):Eis)*
      (star (gain c q)*(N (n:Eis) H-gain c q*offset k c r z (N n A))) =
      (star (beta r z)*star (gain c q)*q^2)*(error n k c r z (N n A):Eis) := by
    rw [Int.cast_mul,NormGrid.norm_eis]
    linear_combination star (beta r z)*star (gain c q)*h.residual k hq
  have t := congrArg re m
  rw [re_mul _ (star _ * _),linear,re_mul _ (Int.cast _),weight] at t
  simpa using t

#print axioms weight
#print axioms linear
#print axioms Factors.scalar

end Piv

end ThreeCubesResearch.QC
