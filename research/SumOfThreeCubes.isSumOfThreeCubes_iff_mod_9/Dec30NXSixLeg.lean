import Dec30NXSixGrid

/-! Quadratic reciprocity and direct lifting for the square root of six. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

def Classes (p : ℕ) : Prop := p%24=5 ∨ p%24=23

variable {p : ℕ}

theorem no2 : ∀ x : ZMod 3, ((2:ℤ):ZMod 3)≠ x*x := by decide

theorem leg (hp : p.Prime) (j : Classes p) : ∃ x : ℤ, (p:ℤ)∣x^2-6 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (3:ℕ).Prime := ⟨Nat.prime_three⟩
  unfold Classes at j
  have q : legendreSym 3 p= -1 := by
    rw [legendreSym.mod,show (p:ℤ)%(3:ℕ)=2 by omega,legendreSym.eq_neg_one_iff]
    rintro ⟨t,k⟩
    exact no2 _ k
  have f : legendreSym p 6=1 := by
    rw [show (6:ℤ)=2*3 by decide,legendreSym.mul,legendreSym.at_two (by omega),
      ZMod.χ₈_nat_mod_eight,show (3:ℤ)=((3:ℕ):ℤ) by norm_num]
    rcases j with h|h
    · rw [← legendreSym.quadratic_reciprocity_one_mod_four (by omega) (by decide),q,
        show p%8=5 by omega]
      decide
    rw [legendreSym.quadratic_reciprocity_three_mod_four (by decide) (by omega),q,
      show p%8=7 by omega]
    decide
  have h : IsSquare ((6:ℤ):ZMod p) := by
    by_contra i
    have := (legendreSym.eq_neg_one_iff p).mpr i
    omega
  obtain ⟨a,e⟩ := h
  refine ⟨a.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  rw [Int.cast_sub,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,e,sq,sub_self]

theorem lift (hp : p.Prime) (j : Classes p) (n : ℕ) :
    ∃ x : ℤ, (p:ℤ)^n ∣ x^2-6 := by
  have cp : IsCoprime 12 (p:ℤ) := by
    unfold Classes at j
    rcases j with h|h
    · exact ⟨-10*((p:ℤ)/24)-2,5,by omega⟩
    exact ⟨2*((p:ℤ)/24)+2,-1,by omega⟩
  obtain ⟨s,z,v⟩ := cp
  obtain ⟨a,e⟩ := leg hp j
  suffices h : ∀ k : ℕ, ∃ x : ℤ, (p:ℤ)^(k+1) ∣ x^2-6 by
    obtain ⟨x,q⟩ := h n
    exact ⟨x,(pow_dvd_pow _ (by omega : n≤n+1)).trans q⟩
  intro k
  induction k with
  | zero => exact ⟨a,by simpa using e⟩
  | succ k ih =>
    obtain ⟨x,t⟩ := ih
    let u := x^2-6
    have l : (p:ℤ)∣u := (dvd_pow_self _ (by omega : k+1≠0)).trans t
    have b : (p:ℤ)∣1-2*s*x^2+s^2*x^2*u := by
      obtain ⟨m,r⟩ := l
      refine ⟨z+(s^2*x^2-2*s)*m,?_⟩
      unfold u at r ⊢
      linear_combination -v+(s^2*x^2-2*s)*r
    refine ⟨x-s*x*u,?_⟩
    rw [pow_succ,show (x-s*x*u)^2-6=(x^2-6)*(1-2*s*x^2+s^2*x^2*u) by unfold u;ring]
    exact mul_dvd_mul t b

#print axioms leg
#print axioms lift
end Toric.Six

end ThreeCubesResearch.NX
