import Dec26MAMobiusRoot

/-! The denominator of the cubic congruence is invertible, and the
prescribed Eisenstein ratio has primitive numerator and denominator. -/
namespace ThreeCubesResearch.Mobius

variable {S G t Q U x y d : ℤ}

theorem restrict_right (h : IsCoprime x y) (hd : d∣y) : IsCoprime x d := by
  obtain ⟨r,hr⟩ := hd
  rw [hr] at h
  exact h.of_mul_right_left

theorem base (hs : S=1+9*Q^2*U*t) (hg : G=Q^3*t) : IsCoprime S G := by
  have hq : IsCoprime S Q := by
    rw [show S=1+Q*(9*Q*U*t) by rw [hs];ring]
    exact isCoprime_one_left.add_mul_left_left _
  rw [hg]
  exact hq.pow_right.mul_right (by rw [hs];exact isCoprime_one_left.add_mul_right_left _)

theorem j_prime (h : IsCoprime S G) : IsCoprime (j S G) G := by
  rw [show j S G=S^9+G*(-84*S^6+1623*S^3*G-21952*G^2) by unfold j;ring]
  exact h.pow_left.add_mul_left_left _

theorem invertible (h : IsCoprime S G) (h9 : 9∣G) (h28 : 28∣G) :
    IsCoprime (j S G) (9*S*G) := by
  have h1 := j_prime h
  refine ((restrict_right h1 h9).mul_right ?_).mul_right h1
  have h2 := (restrict_right h h28).mul_right h
  rw [show j S G= -((28*G)^3)+S*(S^8-84*S^5*G+1623*S^2*G^2) by unfold j;ring]
  exact h2.symm.pow_left.neg_left.add_mul_left_left _

theorem primitive (h : IsCoprime S G) (hd : 234∣G) :
    IsCoprime (a S G) (b S G) := by
  have hb : IsCoprime (b S G) G := h.pow_left.add_mul_right_left _
  have hi := (restrict_right hb hd).mul_right hb
  rw [show a S G= -(234*G)+3*b S G by unfold a b;ring]
  exact hi.symm.neg_left.add_mul_right_left _

theorem three (h : IsCoprime S G) (hd : 3∣G) :
    3∣a S G ∧ ¬9∣a S G ∧ ¬3∣b S G := by
  have hs := restrict_right h hd
  have h1 : ¬3∣S^3 := by
    intro he
    exact Int.prime_three.not_isUnit (hs.pow_left.symm.isUnit_of_dvd he)
  unfold a b
  omega

#print axioms restrict_right
#print axioms base
#print axioms j_prime
#print axioms invertible
#print axioms primitive
#print axioms three
end ThreeCubesResearch.Mobius
