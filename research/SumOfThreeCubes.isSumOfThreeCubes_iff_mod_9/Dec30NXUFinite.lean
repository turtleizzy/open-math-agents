import Dec30NXUTransfer

/-! Smooth residues on the fixed pair-sum equation at good primes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

variable {p : ℕ} [Fact p.Prime]

theorem residue (hp : 5≤p) {u : ZMod p} (hu : u≠0) :
    ∃ b d : ZMod p, F u b d=0 ∧ (u*(2*b+u)≠0 ∨ -(3*d^2)≠0) := by
  have nz (a : ℕ) (h : 0<a) (h' : a<p) : (a : ZMod p)≠0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt h h') ((CharP.cast_eq_zero_iff (ZMod p) p a).1 e)
  have h2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have h4 : (4:ZMod p)≠0 := nz 4 (by decide) (by omega)
  obtain ⟨x,y,v,k⟩ := PairSumFibers.finite_mordell hp (16*u^4*(u^2+4))
  let b := (y/(4*u^2)-u)/2
  let d := x/(4*u)
  have q : x=4*u*d := by dsimp [d];field_simp
  have m : y=4*u^2*(2*b+u) := by dsimp [b];field_simp;ring
  rw [q,m] at v k
  refine ⟨b,d,?_,?_⟩
  · apply mul_left_cancel₀ (show (64:ZMod p)*u^3≠0 by
      rw [show (64:ZMod p)=4^3 by ring]
      exact mul_ne_zero (pow_ne_zero _ h4) (pow_ne_zero _ hu))
    rw [mul_zero]
    unfold F
    linear_combination v
  rcases k with h|h
  · exact .inr (neg_ne_zero.mpr (mul_ne_zero h3 (pow_ne_zero _ (right_ne_zero_of_mul h))))
  exact .inl (mul_ne_zero hu (right_ne_zero_of_mul h))

#print axioms residue
end Tangent

end ThreeCubesResearch.NX
