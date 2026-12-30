import Dec26TripleReciprocity

/-! The local cubic character of a cube root of unity at every unramified rational prime. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {q : ℕ} {C A : Eis}

theorem split_exp (h : q%3=1) : exponent q + (q-1)/3 = 3*((q-1)/3*((q-1)/3+1)) := by
  obtain ⟨b,e⟩ : ∃ b, q=3*b+1 := ⟨q/3,by omega⟩
  unfold exponent
  rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<3),
    show (3*b+1)^2-1=3*(3*b*b+2*b) by rw [show (3*b+1)^2=3*(3*b*b+2*b)+1 by ring];omega,
    Nat.mul_div_cancel_left _ (by decide : 0<3)]
  ring

theorem root_value (h : q≠3) : Value q root (root^exponent q) := by
  have e : (root^exponent q)^3=1 := by rw [←pow_mul,mul_comm,pow_mul,
    primitive_root.pow_eq_one,one_pow]
  rw [Value,if_neg h]
  split_ifs with s
  · refine ⟨e,?_⟩
    intro F _ _ f
    rw [show root.norm=1 by decide +kernel,Int.cast_one,one_mul,map_pow,←pow_add,
      split_exp s,pow_mul,←map_pow,primitive_root.pow_eq_one,map_one,one_pow]
  exact ⟨e,fun f => (map_pow f root (exponent q)).symm⟩

theorem rotated_value (p : q.Prime) (h : q≠3) (n : ¬(q:ℤ)∣C.norm)
    (i : (q:ℤ)∣C.im) (v : Value q (root*C) A) : A=root^exponent q := by
  have r := CubicLocal.mul (CubicLocal.conj (root_value h)) v
  have w : star root*root=1 := by decide +kernel
  rw [←mul_assoc,w,one_mul] at r
  have j : (q:ℤ)∣(C*C).im := by
    obtain ⟨s,k⟩ := i
    rw [im_mul,k]
    exact ⟨2*s*C.re-q*s^2,by ring⟩
  have t := CubicLocal.trivial p n (by intro r;contradiction) (fun _ => j) r
  have l := congrArg (fun u => root^exponent q * u) t
  simpa only [mul_one,← mul_assoc,star_pow,← mul_pow,mul_comm root (star root),
    w,one_pow,one_mul] using l

#print axioms root_value
#print axioms rotated_value
end Tangent

end ThreeCubesResearch.NX
