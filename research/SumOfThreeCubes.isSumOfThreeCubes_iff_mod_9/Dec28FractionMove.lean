import Dec28SiftLoss

/-! Obtain both coprimality conditions in a uniformly short interval. -/
namespace ThreeCubesResearch.CubicBalance

open ResidualTransfer IntervalSift
variable {n K b B x : ℤ}

theorem right_mass (hk : 3*n∣K) (cp : IsCoprime b (mass n (1+K*x) b)) :
    IsCoprime (mass n (1+K*x) b) (1+K*x) := by
  let a := 1+K*x
  have ca : IsCoprime a K := ⟨1,-x,by unfold a;ring⟩
  have v := ca.of_isCoprime_of_dvd_right hk
  have t : IsCoprime a (27*n^2) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact v.of_mul_right_left.pow_right.mul_right v.of_mul_right_right.pow_right
  have e : mass n a b ≡ a^6 [ZMOD b] :=
    Int.modEq_iff_dvd.mpr ⟨-27*n^2*b^5,by unfold mass;ring⟩
  have q : IsCoprime a b :=
    (cop_mod cp e).symm.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 6≠0))
  exact (cop_mod (t.mul_right (q.pow_right (n:=6))) (show 27*n^2*b^6 ≡ mass n a b [ZMOD a]
    from Int.modEq_iff_dvd.mpr ⟨a^5,by unfold mass;ring⟩)).symm

theorem move (sm : 210∣K) (hk : 3*n∣K) (kb : K∣b)
    (ne : B≠0) (nb : b≠0) (a : ℤ) :
    ∃ x : ℤ, a≤x ∧ x≤a+28^(B*b).natAbs.primeFactors.card ∧
      IsCoprime B (mass n (1+K*x) b) ∧ IsCoprime (mass n (1+K*x) b) (1+K*x) := by
  obtain ⟨x,l,u,r⟩ := avoid sm kb (mul_ne_zero ne nb) n a
  exact ⟨x,l,u,r.of_mul_left_left,right_mass hk r.of_mul_left_right⟩

#print axioms move

end ThreeCubesResearch.CubicBalance
