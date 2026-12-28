import Dec27GESharpSeed

/-! Explicit height estimates for the coefficient-one reciprocal rows. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit.Sharp

variable {H n u p Y U P v : ℤ}

private theorem estimate (hh : 0≤H) (hv : 600*(H+1)≤v)
    (hp : v^2≤P) (hu : 0≤U) (h1 : P^3≤2*v*U)
    (h2 : U^3≤2*P^3+3*U*P*Y) :
    H<3*P ∧ (3*P)^4<2000*Y ∧ H*(2*U)^3<Y^2 ∧ P≤U := by
  have v0 : 0<v := by omega
  have p0 : 0<P := by nlinarith
  have u1 : 300*(H+1)*P^2≤U := by
    apply le_of_mul_le_mul_left _ (show 0<2*v by omega)
    apply le_trans _ h1
    have q : 2*v*(300*(H+1))≤P := by nlinarith [mul_le_mul_of_nonneg_left hv v0.le]
    nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg P)]
  have u2 : 2*P≤U := by
    nlinarith [mul_nonneg hh (sq_nonneg P)]
  have u0 : 0<U := by omega
  have u5 : P^5≤4*U^2 := by
    apply le_of_mul_le_mul_left _ p0
    have h := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith only [h,mul_le_mul_of_nonneg_right hp (sq_nonneg U)]
  have bound : U^2≤6*P*Y := by
    apply le_of_mul_le_mul_left _ u0
    have x := pow_le_pow_left₀ (by positivity) u2 3
    nlinarith only [x,h2,show 0<P^3 by positivity]
  have small : P^4≤24*Y := by
    apply le_of_mul_le_mul_left _ p0
    nlinarith only [u5,bound]
  have positive : 0<Y := by nlinarith [show 0<P^4 by positivity]
  refine ⟨by nlinarith,by nlinarith,?_,by omega⟩
  apply lt_of_mul_lt_mul_left _ u0.le
  have sq := pow_le_pow_left₀ (sq_nonneg U) bound 2
  have sep : 288*H*P^2<U := by nlinarith [mul_nonneg hh (sq_nonneg P),show 0<P^2 by positivity]
  nlinarith only [mul_lt_mul_of_pos_right sep (show 0<Y^2 by positivity),mul_le_mul_of_nonneg_left sq hh]

theorem height {r : State ℤ} (hn : 3≤n) (hh : 0≤H)
    (q : Pair n 1 r.x r.y r.l p u) (neg : r.x<0)
    (tall : n^2+600*(H+1)< |r.x|) (order : |r.y|≤|r.x|)
    (eq : n=u^3+p^3+3*u*p*Y) :
    H< |3*p| ∧ |3*p|^4<2000*|Y| ∧ H*|p-u|^3< |Y|^2 := by
  have size : 600*(H+1)≤|r.x| := by nlinarith
  have yp : r.y*p= |r.x|^3-n^2 := by
    rw [abs_of_neg neg]
    linear_combination -q.first
  have hp : |r.x|^2≤|p| := by
    by_contra! lt
    have a := mul_le_mul order (show |p| ≤ |r.x|^2-1 by omega)
      (abs_nonneg p) (abs_nonneg r.x)
    rw [←abs_mul] at a
    nlinarith only [a,yp,le_abs_self (r.y*p),tall,hh]
  have np : 2*|n|≤|p|^3 := by
    rw [abs_of_pos (by omega : 0<n)]
    have pn : n< |p| := by nlinarith
    nlinarith [mul_nonneg (show 0≤|p|-2 by omega) (sq_nonneg |p|)]
  have h1 : |p|^3≤2*|r.x| * |u| := by
    have t := abs_sub_abs_le_abs_sub (1*p^3) n
    rw [q.second,one_mul,abs_mul,abs_pow] at t
    nlinarith
  have h2 : |u|^3≤2*|p|^3+3*|u| * |p| * |Y| := by
    have f : |u^3|≤|n|+|p^3|+|3*u*p*Y| := by
      rw [show u^3=n-p^3-3*u*p*Y by linear_combination -eq]
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    rw [abs_pow,abs_pow,abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at f
    linarith only [f,np,abs_nonneg n]
  obtain ⟨l,b,c,t⟩ := estimate hh size hp (abs_nonneg u) h1 h2
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
  refine ⟨l,b,lt_of_le_of_lt ?_ c⟩
  have z : |p-u|≤2*|u| := (abs_sub _ _).trans (by omega)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) z 3) hh

#print axioms height
end ThreeCubesResearch.GURec.State.Shift.Orbit.Sharp
