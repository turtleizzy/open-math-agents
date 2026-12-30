import Dec30NXEnergy

/-! The direction has cubic value k cubed. Two linear identities and a norm simplify the pencil in this direction. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

theorem norm_pair (v : Vec Eis) : (pairProd v).norm=v.r.norm*v.s.norm := by
  apply Int.cast_injective (α:=Eis)
  simp only [Int.cast_mul,norm_eis,pairProd,star_mul,star_star]
  ring

theorem norm_cb {v : Vec Eis} (h : zeroLine v) :
    v.t.norm*v.s.norm=(big v)^2+big v*kappa v+(kappa v)^2 := by
  have a : v.t.norm*v.s.norm=(v.t*star v.s).norm := by
    apply Int.cast_injective (α:=Eis)
    simp only [Int.cast_mul,norm_eis,star_mul,star_star]
    ring
  rw [a,pair_aligned h]
  simp [norm_formula,W,re_mul,im_mul,star_mk]
  ring

theorem near_norm {v : Vec Eis} (h : zeroLine v) :
    (big v)^3=(kappa v)^3+v.t.norm*(pairProd v).norm := by
  rw [norm_pair]
  have t := norm_cb h
  unfold big at t ⊢
  linear_combination -v.r.norm*t

theorem step_value {v : Vec Eis} (h : zeroLine v) :
    value (step v)=(kappa v)^3 := by
  have e (p : Eis) : (-W*star p).norm=p.norm := by
    simp [norm_formula,W,re_star,im_star,re_mul,im_mul]
    ring
  rw [value,step]
  simp only [e]
  linear_combination near_norm h

theorem polarized (v : Vec Eis) (d : Eis) :
    (other v*d).re^2-(other v*d).re*(other v*d).im+(other v*d).im^2 =
      v.r.norm*v.t.norm*d.norm := by
  rw [←norm_formula]
  apply Int.cast_injective (α:=Eis)
  simp only [Int.cast_mul,norm_eis,other,star_mul,star_star]
  ring

theorem connect_u {v : Vec Eis} (h : zeroLine v) (d : Eis) :
    v.s.norm*((other v*d).re+(other v*d).im)+
      (2*big v+kappa v)*(d*pairProd v).re-(big v+2*kappa v)*(d*pairProd v).im=0 := by
  have e : (v.s.norm:Eis)*(other v*d) =
      (star W*big v-W*kappa v)*(d*pairProd v) := by
    rw [←pair_aligned' h,norm_eis,pairProd,other]
    ring
  generalize other v*d=t at e ⊢
  generalize d*pairProd v=q at e ⊢
  have a := congrArg QuadraticAlgebra.re e
  have b := congrArg QuadraticAlgebra.im e
  simp [W,re_mul,im_mul,star_mk] at a b
  linear_combination a+b

theorem connect_c {v : Vec Eis} (h : zeroLine v) (d : Eis) :
    v.t.norm*((d*pairProd v).re-2*(d*pairProd v).im)+
      big v*trE (other v*d)+kappa v*((other v*d).re+(other v*d).im)=0 := by
  have e : (v.t.norm:Eis)*(d*pairProd v) =
      (W*big v-star W*kappa v)*(other v*d) := by
    rw [←pair_aligned h,norm_eis,pairProd,other]
    ring
  generalize other v*d=t at e ⊢
  generalize d*pairProd v=q at e ⊢
  have a := congrArg QuadraticAlgebra.re e
  have b := congrArg QuadraticAlgebra.im e
  simp [W,re_mul,im_mul,star_mk] at a b
  unfold trE
  linear_combination a-2*b

#print axioms near_norm
#print axioms step_value
#print axioms connect_u
#print axioms connect_c

end ThreeCubesResearch.NX
