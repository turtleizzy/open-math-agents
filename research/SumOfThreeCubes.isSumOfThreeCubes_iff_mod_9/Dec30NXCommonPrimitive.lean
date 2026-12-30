import Dec30NXCommonClean

/-! Consistent orientation prevents the product from vanishing in both components. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {X : Eis} {n : ℤ} {p : ℕ} [hp : Fact p.Prime]

theorem reduce_zero (w : (p:ℤ)∣X.norm) (t : ¬EqE (p:ℤ) 0 X) :
    IsCoprime X.im (p:ℤ) := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w
  rw [norm_formula] at e
  push_cast at e
  apply prime_of_cast
  intro i
  rw [i,mul_zero,sub_zero,zero_pow (by decide),add_zero] at e
  exact t ⟨(Int.modEq_zero_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (eq_zero_of_pow_eq_zero e))).symm,(Int.modEq_zero_iff_dvd.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp i)).symm⟩

theorem reduced_trace (q : 4<p) (w : (p:ℤ)∣X.norm) (t : ¬EqE (p:ℤ) 0 X) :
    ((2*X.re-X.im:ℤ):ZMod p)≠0 := by
  have i := cast_of_prime (reduce_zero w t)
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w
  rw [norm_formula] at e
  push_cast at e ⊢
  intro r
  exact mul_ne_zero (Step.units q).2 (pow_ne_zero 2 i)
    (by linear_combination 4*e-(2*(X.re:ZMod p)-X.im)*r)

theorem prime_trace (q : 4<p) (l : X.norm=(p:ℤ)) :
    ((2*X.re-X.im:ℤ):ZMod p)≠0 := by
  apply reduced_trace q (by rw [l])
  intro i
  obtain ⟨Y,r⟩ := eq_dvd.mp i
  rw [r,zero_add,map_mul] at l
  have e : ((p:ℤ):Eis).norm=(p:ℤ)^2 := by simp [norm_formula]
  rw [e] at l
  exact not_unit_pow (Nat.prime_iff_prime_int.mp hp.out) 1 ⟨Y.norm,by simpa using l.symm⟩

theorem Clean.primitive (a : Clean n X) (w : (p:ℤ)∣X.norm) : IsCoprime X.im (p:ℤ) := by
  obtain ⟨s,t⟩ := a.2 p hp.out w
  apply reduce_zero w
  intro i
  obtain ⟨Y,h⟩ := eq_dvd.mp i
  apply t
  rw [h,zero_add,map_mul,map_intCast]
  simp

#print axioms prime_trace
#print axioms Clean.primitive

end Common

end ThreeCubesResearch.NX
