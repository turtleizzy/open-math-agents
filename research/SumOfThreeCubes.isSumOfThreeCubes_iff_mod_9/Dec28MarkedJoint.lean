import Dec28MarkedTune
import Dec28MarkedFits
import Dec28RelativeMoving

/-! Every prescribed mark is compatible with arbitrary relative accuracy at the oriented levels. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {a b c i v L : ℤ} {S : Eis}

theorem project_angle (n v w : ℤ)
    (q : 3*(2*L^2)^2*difference S^2≤S.norm) :
    (2*L^2)^2*(9*n*difference S*v^3*w^6)^2 ≤ S.norm*(27*n^2*v^6*w^12) := by
  have h := mul_le_mul_of_nonneg_right q (show 0≤27*n^2*v^6*w^12 by positivity)
  linarith only [h]

theorem joint (r : Range n P M) (h : Level n) (p : 0<L) (B : ℤ) :
    Marked n L B M := by
  have hr : 1≤2*L^2 := by nlinarith
  obtain ⟨a,b,c,t,S,s,q⟩ := setup r h hr
  obtain ⟨v,dv,pv,ev⟩ := signed_factor r s
  obtain ⟨u,w,J,pu,pw,nj,e,cp⟩ := tune s r p pv ev
  have pn := r.ne
  have ps := s.good.pos
  have pa := s.pos
  have pm := r.pos
  obtain ⟨hu,hv⟩ := rotor_growth n v w S
  have z := growth_fits (T:=fun i => rotor S n (v*(w*i)^2)) p
    (by positivity : 0<a*u^6) (by positivity) e
    (project_angle n v w q) (curve_six a b c u) hu hv n
  have prod : 0<16*(M:ℤ)*S.norm := by positivity
  obtain ⟨i,d,fit⟩ := multiple_in z (mul_ne_zero nj prod.ne')
  exact s.deliver r h p (dvd_pow
    (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left ..) d) u) (by decide))
    (dvd_mul_of_dvd_left dv _) (cp i (dvd_trans (dvd_mul_right ..) d)) fit B

#print axioms joint

end ThreeCubesResearch.CubicBalance
