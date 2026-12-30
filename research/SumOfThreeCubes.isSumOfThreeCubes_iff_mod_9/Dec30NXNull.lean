import Dec30NXPhaseDiv

/-! For nonzero k the kernel consists of the single direction, even when the other determinant factor vanishes. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

theorem middle_k {v : Vec Eis} (h : kappa v≠0) : v.s≠0 := by
  intro g
  simp [kappa,g] at h

theorem last_k {v : Vec Eis} (h : kappa v≠0) : v.t≠0 := by
  intro g
  simp [kappa,g] at h

theorem null_trace {v : Vec Eis} {X : Row} (h : zeroLine v) (hx : Link v X 0) :
    v.t.norm*trE (other v*X.d) =
      v.r.norm*(-X.e*v.r.norm-3*X.x*v.t.norm) := by
  have a := congrArg Vec.s hx
  have b := congrArg star a
  simp only [cross,action,dual,sc,star_mul,star_sub,star_add,star_star,
    star_zero,star_intCast] at b
  have p : (v.t.norm:Eis)*(other v*X.d) =
      v.r.norm*(X.e*(v.t*star v.s)-(1-W)*X.x*(v.t.norm:Eis)) := by
    simp only [other,norm_eis]
    linear_combination v.r*v.t*b
  have e := congrArg trE p
  generalize other v*X.d=m at e ⊢
  have k := zero_sum h
  generalize v.t*star v.s=n at k e
  simp [trE,W,re_mul,im_mul] at k e ⊢
  linear_combination e+v.r.norm*X.e*k

theorem null_x {v : Vec Eis} {X : Row} (h : zeroLine v) (hk : kappa v≠0)
    (hx : Link v X 0) :
    v.t.norm*X.x+big v*X.e=0 := by
  have e := row_plane h (middle_k hk) hx
  have f := norm_cb h
  have j := null_trace h hx
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) hk)
  simp only [big] at e f ⊢
  linear_combination v.t.norm*e-j-X.e*f

theorem null_d {v : Vec Eis} {X : Row} (h : zeroLine v) (hk : kappa v≠0)
    (hx : Link v X 0) :
    v.t.norm*X.d=X.e*(W*star (pairProd v)) := by
  let Y := merge v.t.norm X.e X (step v)
  have a : Link v Y 0 := by
    simpa using merge_link hx (step_link h) v.t.norm X.e
  have e : Y.e=0 := by simp [Y,merge,step];ring
  have x : Y.x=0 := by
    simp only [Y,merge,step]
    linear_combination null_x h hk hx
  have b := congrArg Vec.s a
  simp [cross,action,x,e,sc] at b
  have d : Y.d=0 := by
    by_contra r
    have c := last_k hk
    simp [c,r] at b
  simp only [Y,merge,step] at d
  linear_combination d

#print axioms null_trace
#print axioms null_x
#print axioms null_d

end ThreeCubesResearch.NX
