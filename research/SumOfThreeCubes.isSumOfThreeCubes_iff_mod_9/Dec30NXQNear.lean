import Dec30NXQPell

/-! Removing all common prime factors of a coefficient and its tangent norm. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

structure Near (n : ℤ) (C : Eis) : Prop where
  eq : ∃ d : ℤ, n*(C.norm-1)=d^3
  tri : ¬3∣C.norm
  real : ∀ p : ℕ, p.Prime → (p:ℤ)∣n → (p:ℤ)∣C.im

variable {n : ℤ} {C : Eis}

theorem Near.reduce {n : ℤ} (i : Near n C) (h : n≠0) : ∃ m z : ℤ, n=m*z^3 ∧ Good m C := by
  obtain ⟨d,l⟩ := i.eq
  by_cases j : IsCoprime n C.norm
  · exact ⟨n,1,by ring,⟨-d,n,by linear_combination -l⟩,j,i.tri,i.real⟩
  obtain ⟨p,hp,f,r⟩ := DyadicNorm.common_prime j
  have dv : (p:ℤ)∣d^3 := l ▸ dvd_mul_of_dvd_left f _
  obtain ⟨s,a⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow dv
  have b : IsCoprime (p:ℤ) (C.norm-1) := by
    obtain ⟨t,w⟩ := r
    exact ⟨t,-1,by linear_combination -w⟩
  have g : (p:ℤ)^3∣n*(C.norm-1) := ⟨s^3,by rw [l,a,mul_pow]⟩
  obtain ⟨m,e⟩ := (b.pow_left (m:=3)).dvd_of_dvd_mul_right g
  have v : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have a' : m≠0 := by intro q;rw [q,mul_zero] at e;exact h e
  have u : Near m C := by
    refine ⟨⟨s,?_⟩,i.tri,fun q hq t => i.real q hq (by rw [e];exact dvd_mul_of_dvd_right t _)⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 v)
    rw [←mul_assoc,←e,l,a,mul_pow]
  obtain ⟨t,z,c,o⟩ := u.reduce a'
  exact ⟨t,p*z,by rw [e,c];ring,o⟩
termination_by n.natAbs
decreasing_by
  rw [e,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have q := Nat.mul_lt_mul_of_pos_right
    (one_lt_pow₀ hp.one_lt (by decide : (3:ℕ)≠0)) (Int.natAbs_pos.mpr a')
  simpa using q

#print axioms Near.reduce
end Tangent

end ThreeCubesResearch.NX
