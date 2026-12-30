import Dec30NXProject

/-! The quadratic form attached to an unmarked row computes the norm of its multiplier. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def herm (u : Vec Eis) := u.r*star u.r+u.s*star u.t+u.t*star u.s

theorem orthogonal {v m : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {p : Eis} (hm : cross v m = sc p (dual v)) :
    dot (dual v) m=0 := by
  have a := congrArg Vec.r hm
  have b := congrArg Vec.t hm
  apply mul_left_cancel₀ hb
  simp only [cross,sc,dual,zeroLine,dot] at a b h ⊢
  linear_combination star v.s*a-star v.r*b+m.s*h

theorem norm_cross {v m : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {p : Eis} (hm : cross v m=sc p (dual v)) :
    herm m=p*star p := by
  have e := orthogonal h hb hm
  have f := congrArg star e
  have a := congrArg Vec.t hm
  have b := congrArg star a
  apply mul_left_cancel₀ (mul_ne_zero hb (star_ne_zero.mpr hb))
  simp only [herm,cross,sc,dual,zeroLine,dot,star_zero,star_add,
    star_sub,star_mul,star_star] at e f h a b ⊢
  linear_combination
    m.s*star v.s*f+star m.s*v.s*e-m.s*star m.s*h+
    (star v.r*star m.s-star v.s*star m.r)*a+p*star v.s*b

theorem kappa3 (v : Vec Eis) :
    (3:Eis)*kappa v=(1-W)*v.t*star v.s+(1-star W)*star v.t*v.s := by
  apply QuadraticAlgebra.ext <;>
    simp [W,kappa,re_mul,im_mul,re_star,im_star] <;> ring

theorem row_plane {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) :
    3*big v*X.x+X.e*v.s.norm+trE (other v*X.d)=0 := by
  have e := orthogonal h hb hx
  apply Int.cast_injective (α:=Eis)
  simp only [trE_cast,other,action,dual,dot,star_mul,star_star,Int.cast_ofNat,
    Int.cast_mul,Int.cast_add,Int.cast_zero,norm_eis] at e ⊢
  have f : (big v:Eis)=v.r*star v.r+kappa v := by rw [big,Int.cast_add,norm_eis]
  unfold zeroLine at h
  linear_combination e+3*(X.x:Eis)*f+2*(X.x:Eis)*h+(X.x:Eis)*(kappa3 v)-
    (X.x:Eis)*(v.s*star v.t+v.t*star v.s)*Wtrace

theorem raw_energy {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) :
    p.norm= -3*kappa v*X.x^2-X.x*X.e*v.s.norm+v.t.norm*X.d.norm+
      X.e*trE (X.d*pairProd v)-X.x*trE (star W*other v*X.d) := by
  have e := norm_cross h hb hx
  apply Int.cast_injective (α:=Eis)
  simp only [herm,trE_cast,other,pairProd,action,star_add,star_mul,star_star,
    star_intCast,Int.cast_ofNat,Int.cast_neg,Int.cast_pow,Int.cast_mul,Int.cast_add,
    Int.cast_sub,norm_eis] at e ⊢
  unfold zeroLine at h
  have sq := omega_sq Wtrace Wnorm
  have sq' := omega_sq (w:=star W) (z:=W) (by rw [add_comm]; exact Wtrace)
    (by rw [_root_.mul_comm]; exact Wnorm)
  linear_combination -e+(X.x:Eis)^2*((kappa3 v)+h+v.s*star v.t*sq+v.t*star v.s*sq')+
    (X.x:Eis)*(X.d*v.r*star v.t+star X.d*star v.r*v.t+X.e*v.s*star v.s)*Wtrace

theorem energy {v : Vec Eis} (h : zeroLine v) (hb : v.s≠0)
    {X : Row} {p : Eis} (hx : Link v X p) :
    p.norm=3*v.r.norm*X.x^2+3*X.x*((other v*X.d).re-(other v*X.d).im)+
      v.t.norm*X.d.norm+X.e*trE (X.d*pairProd v) := by
  have e (r d : Eis) : trE (r*d)-trE (star W*r*d)=3*((r*d).re-(r*d).im) := by
    simp [trE,W,re_mul,im_mul,star_mk]
    ring
  have t := row_plane h hb hx
  unfold big at t
  linear_combination raw_energy h hb hx-X.x*t+X.x*(e (other v) X.d)

#print axioms norm_cross
#print axioms row_plane
#print axioms energy

end ThreeCubesResearch.NX
