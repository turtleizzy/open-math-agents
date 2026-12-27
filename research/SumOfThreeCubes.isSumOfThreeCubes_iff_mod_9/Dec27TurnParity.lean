import Dec27TurnPrimitive

/-! A global parity obstruction to a full-divisor match. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression EisensteinCube

variable {a b d r s t q f w : ℤ}

set_option maxHeartbeats 450000 in
private theorem table : ∀ a b q : ZMod 9,
    (a+b)^2=4 → a^2-a*b+b^2=q^3 →
    3*(b-a)=0 ∧ 3*a≠0 ∧ 3*(a^2-a*b+b^2)≠0 := by
  decide

theorem primary_factors (h : IsCoprime a b) (he : a^2-a*b+b^2=q^3)
    (hr : ((a+b:ℤ):ZMod 9)^2=4) :
    ∃ u v : ℤ, q=u^2-u*v+v^2 ∧ b-a=3*u*v*(u-v) ∧
      a+b=(u+v)*(u-2*v)*(2*u-v) := by
  rw [Int.cast_add] at hr
  have e := congrArg (fun x : ℤ => (x:ZMod 9)) he
  push_cast at e
  obtain ⟨h1,h2,h3⟩ := table _ _ _ hr e
  have r9 (x : ℤ) : 3*(x:ZMod 9)=0 ↔ 3∣x := by
    rw [show (3:ZMod 9)=((3:ℤ):ZMod 9) by norm_num,←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  rw [←Int.cast_sub,r9] at h1
  have hu : ¬(3:ℤ)∣a := fun hd => h2 ((r9 _).mpr hd)
  have hc : IsCoprime 3 (a^2-a*b+b^2) := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    exact h3 (by simpa using (r9 _).mpr hd)
  obtain ⟨u,v,ha,hb⟩ := parametrized h hc (Int.modEq_iff_dvd.mpr h1) hu he
  refine ⟨u,v,?_,?_,?_⟩
  · apply (show Odd 3 by decide).pow_injective
    change q^3=(u^2-u*v+v^2)^3
    rw [←he,ha,hb]
    unfold realCube imagCube
    ring
  · rw [ha,hb]
    unfold imagCube
    ring
  · rw [ha,hb,sum_factors]

theorem force_even (hd : d≠0) (hc : IsCoprime d q)
    (hst : IsCoprime t s) (huv : IsCoprime (U d r 1 t s) (V r 1 t s))
    (hr : ((d*H t s d:ℤ):ZMod 9)^2=4)
    (h : Point d r s t d q f w) : 2∣d*H t s d := by
  have cp := coprime_match hd hc hst huv h
  have e := mul_left_cancel₀ hd h.2.2.1
  have he : (-f)^2-(-f)*(f+d*H t s d)+(f+d*H t s d)^2=q^3 := by
    linear_combination e
  obtain ⟨u,v,_,_,eu⟩ := primary_factors cp he (by rwa [neg_add_cancel_left])
  rw [neg_add_cancel_left] at eu
  rw [eu]
  have ev : ∀ x y : ZMod 2, (x+y)*(x-2*y)*(2*x-y)=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact ev _ _

#print axioms primary_factors
#print axioms force_even
end ThreeCubesResearch.ReciprocalPlane.Turn
