import Dec28EBTanDiv
import Dec28EBGridSmall

/-! Columns and singular linear products at the ramified prime. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

theorem imag_multiple (n : ℤ) (B : Vec Eis) : 3 ∣ (N (n:Eis) B).im := by
  let t (v : Eis) : ℤ := v.re*v.im*(v.re-v.im)
  have c (v : Eis) : (v^3).im=3*t v := by rw [imag_cube];unfold t;ring
  refine ⟨t B.r+n*t B.s+n^2*t B.t-(n:Eis).re*(B.r*B.s*B.t).im,?_⟩
  unfold N
  rw [show 3*(n:Eis)*B.r*B.s*B.t=((3*n:ℤ):Eis)*(B.r*B.s*B.t) by push_cast;ring,
    ←Int.cast_pow]
  simp only [im_add,im_sub,im_mul,im_intCast,re_intCast,Int.cast_id,c]
  ring

private theorem prod_zero : ∀ n r s t u v w : ZMod 3,
    r^3+n*s^3+n^2*t^3=0 → u^3+n*v^3+n^2*w^3=0 → r*w+s*v+t*u=0 →
      r*u+n*(s*w+t*v)=0 ∧ r*v+s*u+n*t*w=0 := by
  decide +kernel

theorem product_three {n : ℤ} {X Y : Vec ℤ}
    (x : 3∣N n X) (y : 3∣N n Y) (t : (mul n X Y).t=0) :
    3∣(mul n X Y).r ∧ 3∣(mul n X Y).s := by
  have f (V : Vec ℤ) (u : 3∣N n V) :
      (V.r:ZMod 3)^3+n*V.s^3+n^2*V.t^3=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (N n V) 3).mpr u
    unfold N at h
    push_cast at h
    simpa only [show (3:ZMod 3)=0 by decide,zero_mul,sub_zero] using h
  have g := prod_zero n X.r X.s X.t Y.r Y.s Y.t (f X x) (f Y y) (by
    have h := congrArg (Int.castRingHom (ZMod 3)) t
    simpa [mul] using h)
  rw [show (3:ℤ)=((3:ℕ):ℤ) from rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [mul] using g

#print axioms imag_multiple
#print axioms product_three

end ThreeCubesResearch.FixedGrid
