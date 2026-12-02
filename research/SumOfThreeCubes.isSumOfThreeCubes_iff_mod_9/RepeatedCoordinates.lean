import TangentAtInfinity

/-! A local obstruction for repeated coordinates. This applies to a proper
subfamily of the three-cube equation at 114, although the full equation
has integral local points everywhere. -/

namespace ThreeCubesResearch.RepeatedCoordinates

open CubicPath TangentAtInfinity

/-- If 2x³+y³ is anisotropic modulo p and p divides n to exponent one or
two, the homogeneous repeated-coordinate section has no affine rational point. -/
theorem exclude {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : (p:ℤ) ∣ n)
    (hn3 : ¬(p:ℤ)^3 ∣ n) (anisotropic : ∀ x y : ZMod p, 2*x^3+y^3=0 → x=0 ∧ y=0)
    {a b d : ℤ} (hd : d≠0) : 2*a^3+b^3≠n*d^3 := by
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  suffices go : ∀ k : ℕ, ∀ a b d : ℤ, d.natAbs=k → d≠0 → 2*a^3+b^3≠n*d^3 from
    go _ a b d rfl hd
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y z hz h0 eqn
    have hnp : (n : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn
    have modp := congrArg (Int.castRingHom (ZMod p)) eqn
    obtain ⟨hx,hy⟩ := anisotropic x y (by simpa [hnp] using modp)
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hy
    have div : (p:ℤ)^3 ∣ n*z^3 := ⟨2*u^3+v^3,by rw [← eqn,hu,hv]; ring⟩
    have hdvd : (p:ℤ) ∣ z := by
      by_contra h
      exact hn3 ((pp.coprime_iff_not_dvd.2 h).pow_left.pow_right.dvd_of_dvd_mul_right div)
    obtain ⟨w,hw⟩ := hdvd
    have hw0 : w≠0 := fun e => h0 (by simp [hw,e])
    have hs : w.natAbs<k := by
      rw [← hz,hw,Int.natAbs_mul,Int.natAbs_natCast]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hw0)
    apply ih _ hs u v w rfl hw0
    apply mul_left_cancel₀ (pow_ne_zero 3 pp.ne_zero)
    rw [hu,hv,hw] at eqn
    linear_combination eqn

theorem no_repeat_114 (x y d : ℤ) (hd : d≠0) : 2*x^3+y^3≠114*d^3 :=
  exclude (p:=19) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel) hd

private theorem diff {x y z d : ℤ} (hd : d≠0) (he : x^3+y^3+z^3=114*d^3) : x^2≠y^2 := by
  intro e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · apply no_repeat_114 y z d hd
    rw [h] at he
    linear_combination he
  · apply no_repeat_114 0 z d hd
    rw [h] at he
    linear_combination he

theorem every_center_114 (P : Point ℤ) (hp : On 114 P) (hd : P 3≠0) :
    P 0^2≠P 1^2 ∧ P 0^2≠P 2^2 ∧ P 1^2≠P 2^2 := by
  unfold On at hp
  exact ⟨diff hd hp,diff (z:=P 1) hd (by linear_combination hp),
    diff (z:=P 0) hd (by linear_combination hp)⟩

/-- Every affine rational tangent plane at 114 has no rational point on
the cubic at infinity. Integer homogeneous coordinates suffice after
clearing the denominator of any rational point. -/
theorem no_tangent_infinity_114 (P : Point ℤ) (hp : On 114 P) (hd : P 3≠0)
    (x y z : ℤ) (hc : x^3+y^3+z^3=0) (ht : P 0^2*x+P 1^2*y+P 2^2*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  obtain ⟨h01,h02,h12⟩ := every_center_114 P hp hd
  exact zero_at_infinity h01 h02 h12 hc ht

end ThreeCubesResearch.RepeatedCoordinates
