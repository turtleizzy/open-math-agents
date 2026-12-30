import Dec30NXArcSign

/-! The height has degree 201 while the displacement has degree 70. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace SplitShift.Run

variable {n M σ : ℤ} (r : Run n M σ)

noncomputable def vv := -(r.tt^3)/(r.g:ℝ)
noncomputable def aa := -(r.bb^3*r.tt^2)/(3*(r.g:ℝ))
noncomputable def hh := -(3*r.aa*(2*r.aa^2*r.vv)/r.bb)
noncomputable def jj := r.ll*(2*r.bb^3*r.g*r.vv)/(12*(r.g:ℝ)^2*r.bb^2)

theorem lv : Leading 51 r.v r.vv := by
  have f := (Leading.small n (by decide : 51≠0)).sub (r.lt_.pow 3)
  have t := f.over r.hg (h:=r.v) (fun i => by linear_combination -(r.step i).shift.level)
  simpa only [zero_sub,vv] using t

theorem la : Leading 52 r.a r.aa := by
  have f := (r.lP.pad (j:=52) (by decide)).sub ((r.lB.pow 3).mul (r.lt_.pow 2))
  have t := f.over (mul_pos (by norm_num : (0:ℤ)<3) r.hg) (h:=r.a)
    (fun i => by change 3*r.g*r.a i=r.P i-r.B i^3*r.t i^2
                 unfold P
                 linear_combination -(r.step i).shift.coefficient)
  simpa only [Int.cast_ofNat,Int.cast_mul,zero_sub,aa] using t

theorem lh : Leading 201 (fun i => -r.A i) r.hh := by
  have w := (((r.la.pow 2).scale 2).mul r.lv).sub (r.lt_.pad (j:=155) (by decide))
  have f := (r.la.scale 3).mul w
  have t := f.divide (k:=6) (j:=201) r.lB r.signs.1 (h:=r.A) (fun i => (r.step i).shift.difference)
  simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,neg_one_mul,sub_zero,hh] using
    t.scale (-1)

theorem lj : Leading 70 r.j r.jj := by
  have w := ((((r.lB.pow 3).scale 2).mul (Leading.const r.g)).mul r.lv).sub
    (r.lL.pad (j:=69) (by decide))
  have f := (r.lL.mul w).sub (Leading.small (4*r.g^3) (by decide))
  have m := (r.lB.pow 2).scale (12*r.g^2)
  have g := r.hg
  have b := r.signs.1
  have t := f.divide (k:=12) (j:=70) m (by positivity) (h:=r.j) (fun i => by
    have e := (r.step i).shift
    unfold L P
    linear_combination e.formula + (2*r.B i^3*(r.B i^3*n-(r.α*i+r.p)*r.t i))*e.level)
  simpa only [Int.cast_ofNat,Int.cast_mul,Int.cast_pow,sub_zero,jj] using t

#print axioms lv
#print axioms la
#print axioms lh
#print axioms lj
end SplitShift.Run

end ThreeCubesResearch.NX
