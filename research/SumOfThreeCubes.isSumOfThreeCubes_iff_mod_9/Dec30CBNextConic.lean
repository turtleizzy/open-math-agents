import Dec30CBNextGrid

/-! A modulo-eight constraint on exact recovery within the original conic. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

variable {a b c d n : ℤ}

theorem signed_square (h : IsCoprime a b) (p : a%2=1) (e : a*(-8*b)=c^2) :
    a%8=1 ∨ a%8=7 := by
  have two : IsCoprime a 2 := ⟨1,-(a/2),by omega⟩
  have f : IsCoprime a (-8*b) := by
    rw [show (-8:ℤ)= -(2^3) by decide]
    exact two.pow_right.neg_right.mul_right h
  obtain ⟨x,u,t⟩ := exists_associated_pow_of_mul_eq_pow' f e
  have r : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
    have s : ∀ i : ZMod 8, i^2=0 ∨ i^2=1 ∨ i^2=4 := by decide
    have m {z : ℤ} (k : ((x^2:ℤ):ZMod 8)=z) : x^2%8=z%8 :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp k
    rcases s x with i|i|i
    · exact .inl ((m (z:=0) (by push_cast;exact i)).trans rfl)
    · exact .inr (.inl ((m (z:=1) (by push_cast;exact i)).trans rfl))
    exact .inr (.inr ((m (z:=4) (by push_cast;exact i)).trans rfl))
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp at t <;> omega

theorem even_cube {x : ℤ} (e : a=x^3) (h : a%2=0) : 8 ∣ a := by
  have m : 2 ∣ x^3 := by rw [←e];omega
  have j := Int.prime_two.dvd_of_dvd_pow m
  rw [e,show (8:ℤ)=2^3 by decide]
  exact pow_dvd_pow_of_dvd j 3

/-- The slope −1/2 supplies many primitive local points but admits no global
cube ratio on any primitive row at a level congruent to ±3 modulo eight. -/
theorem no_conic (k : n%8=3 ∨ n%8=5) (r : Row n a b c d)
    (p : Primitive a b c) (ne : d≠0) (s : 2*d+c=0) : ¬ Trivial a c := by
  intro t
  have e : a*(-8*b)=c^2 := by
    apply mul_right_cancel₀ (r.nz ne).2.2
    linear_combination -8*r.cube-(4*d^2-2*d*c+c^2)*s
  obtain ⟨i,j,l,g⟩ := p
  have ab : IsCoprime a b := by
    refine ⟨i*(1+l*c)-8*l^2*b,j*(1+l*c),?_⟩
    linear_combination (1+l*c)*g+l^2*e
  have h : Row n a c b d :=
    ⟨by linear_combination r.level,by linear_combination r.cube⟩
  obtain ⟨x,z,y,q,u,v⟩ := h.ratio ne ⟨i,l,j,by linear_combination g⟩ t
  have h₀ := even_cube u (by omega)
  have n₀ := r.level
  rcases show (a%2=1 ∧ b%2=0) ∨ (a%2=0 ∧ b%2=1) by omega with ⟨ha,hb⟩|⟨ha,hb⟩
  · have := even_cube v hb
    have := signed_square ab ha e
    omega
  have := even_cube q ha
  have := signed_square ab.symm hb (c:=c) (by linear_combination e)
  omega

#print axioms signed_square
#print axioms no_conic

end Extract

end ThreeCubesResearch.Bridge
