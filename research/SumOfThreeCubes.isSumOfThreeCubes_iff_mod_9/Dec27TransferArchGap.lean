import Dec27TransferSimultaneous

/-! A height bound from two points in a narrow arc with separated differences. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {x y z a c G H T : ℤ}

theorem archimedean_gap (hp : 0<H) (ht : 1≤T) (hg : 0<G)
    (nx : 0≤x) (ny : 0≤y)
    (ea : a^2+3*x^2=4*H) (ec : c^2+3*y^2=4*H)
    (ba : T^2*a^2≤H) (bc : T^2*c^2≤H)
    (ne : a^2≠c^2) (dv : G∣x-y) :
    36*T^4*G^2≤H := by
  have h1 : 1≤T^2 := by nlinarith
  have hx : H≤x^2 := by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg a)]
  have hy : H≤y^2 := by nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg c)]
  have he : x-y≠0 := by
    intro h
    have e := sub_eq_zero.mp h
    rw [e] at ea
    exact ne (by linarith)
  have hd : G^2≤(x-y)^2 := by
    rw [sq_le_sq,abs_of_pos hg]
    apply Int.le_of_dvd (abs_pos.mpr he)
    rcases le_total 0 (x-y) with e|e
    · rwa [abs_of_nonneg e]
    rwa [abs_of_nonpos e,dvd_neg]
  have hs : 4*H≤(x+y)^2 := by
    rcases le_total x y with h|h
    · nlinarith [mul_le_mul_of_nonneg_left h nx]
    nlinarith [mul_le_mul_of_nonneg_left h ny]
  have hl := mul_le_mul hd hs (by omega) (sq_nonneg _)
  have hb : (T^2*(c^2-a^2))^2≤H^2 := by
    rw [sq_le_sq,abs_of_pos hp,abs_le,mul_sub]
    have hca := mul_nonneg (sq_nonneg T) (sq_nonneg c)
    have haa := mul_nonneg (sq_nonneg T) (sq_nonneg a)
    omega
  have ee : c^2-a^2=3*(x-y)*(x+y) := by linear_combination ec-ea
  rw [ee] at hb
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hb,mul_le_mul_of_nonneg_left hl (show 0≤9*T^4 by positivity)]

#print axioms archimedean_gap

end ThreeCubesResearch.ResidualTransfer
