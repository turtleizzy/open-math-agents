import Dec30NXOrbit

/-! Choose a numerator in a short interval with a prescribed sign. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
variable {K B σ n g i u : ℤ}

theorem window (c : IsCoprime K B) (hk : 0 < K) (hb : 0 < B)
    (hs : σ^2 = 1) (r w : ℤ) :
    ∃ p : ℤ, K*B ≤ p ∧ p < 2*K*B ∧
      σ*p ≡ r [ZMOD K] ∧ σ*p ≡ w [ZMOD B] := by
  obtain ⟨z,hr,hw⟩ := crt c r w
  let p := K*B+(σ*z)%(K*B)
  have hp : σ*p ≡ z [ZMOD K*B] := by
    have q : p ≡ σ*z [ZMOD K*B] := by
      show (K*B+(σ*z)%(K*B))%(K*B) = (σ*z)%(K*B)
      rw [Int.add_emod,Int.emod_self,zero_add,Int.emod_emod,Int.emod_emod]
    rw [show z = σ*(σ*z) from by linear_combination -z*hs]
    exact q.mul_left _
  refine ⟨p,?_,?_,(hp.of_dvd (dvd_mul_right _ _)).trans hr,
    (hp.of_dvd (dvd_mul_left _ _)).trans hw⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ (mul_pos hk hb).ne')
  unfold p
  linarith only [Int.emod_lt_of_pos (σ*z) (mul_pos hk hb)]

theorem Paired.select_coefficient (h : Paired n g K B i u)
    (hk : 0 < K) (hb : 0 < B) (hs : σ^2 = 1) (r : ℤ) :
    ∃ p : ℤ, K*B ≤ p ∧ p < 2*K*B ∧ σ*p ≡ r [ZMOD K] ∧
      σ*p*u ≡ -g*i [ZMOD B] ∧ IsCoprime B (σ*p) := by
  have cu : IsCoprime B u :=
    (coprime_factor (coprime_mod h.cube h.level).symm (dvd_pow_self u (by decide : 3≠0))).symm
  have ci : IsCoprime B i :=
    (coprime_factor (coprime_mod (h.square.of_dvd (dvd_pow_self B (by decide : 2≠0)))
        h.coeff.neg_right).symm (dvd_pow_self i (by decide : 2≠0))).symm
  obtain ⟨w,hw⟩ := solve_linear cu (-g*i)
  obtain ⟨p,lp,up,hp,pw⟩ := window (coprime_mod h.one isCoprime_one_right) hk hb hs r w
  have e := (pw.mul_right u).trans (Int.modEq_iff_dvd.mpr hw)
  exact ⟨p,lp,up,hp,e,(coprime_mod e (h.coeff.neg_right.mul_right ci)).of_mul_right_left⟩

#print axioms window
#print axioms Paired.select_coefficient
end SplitShift

end ThreeCubesResearch.NX
