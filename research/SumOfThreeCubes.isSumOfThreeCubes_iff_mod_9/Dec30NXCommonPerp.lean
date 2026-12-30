import Dec30NXCommonOrdinary

/-! At a prime dividing one norm, the orthogonal direction supplies the missing component. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

def perp (c : ℤ) : Eis := ⟨c,-c⟩

theorem norm_perp (c : ℤ) : (perp c).norm=3*c^2 := by
  simp [perp,norm_formula]
  ring

theorem mark_perp (V : Eis) (c : ℤ) : mark (V*perp c)=3*V.im*c := by
  simp [mark,perp]
  ring

variable {p : ℕ} [hp : Fact p.Prime] {V : Eis}

theorem split_root (v : IsCoprime V.im (p:ℤ)) (w : (p:ℤ)∣V.norm) :
    ∃ x : ZMod p, x^2= -3 := by
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w
  rw [norm_formula] at q
  push_cast at q
  have a := cast_of_prime v
  refine ⟨(2*(V.re:ZMod p)-V.im)/V.im,?_⟩
  field_simp
  linear_combination 4*q

theorem local_perp (q : 4<p) (v : IsCoprime V.im (p:ℤ)) {k : ℕ} (w : k≠0) :
    ∃ c : ℤ, (1:ℤ) ≡ mark (V*perp c) [ZMOD (p:ℤ)^k] ∧ IsCoprime c (p:ℤ) ∧
      IsCoprime (perp c).norm (p:ℤ) := by
  have j : IsCoprime (3:ℤ) (p:ℤ) := prime_of_cast (by simpa using (Step.units q).2)
  obtain ⟨c,i⟩ := inverse ((j.mul_left v).pow_right (n:=k))
  have a := cop_transfer (i.symm.of_dvd (dvd_pow_self _ w)) isCoprime_one_left
  exact ⟨c,by rw [mark_perp];exact i.symm,a.of_mul_left_right,by
    rw [norm_perp]
    exact j.mul_left a.of_mul_left_right.pow_left⟩

#print axioms split_root
#print axioms local_perp

end Common

end ThreeCubesResearch.NX
