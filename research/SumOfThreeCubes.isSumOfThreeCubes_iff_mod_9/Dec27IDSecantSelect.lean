import Dec27IDSecantCriterion
import Dec27MxSupport

/-! A prime pair sum with the residue requirements needed at both
denominators. The Dirichlet argument follows Dec27MxInert and the
finite field root choice follows Dec27CRField. -/
namespace ThreeCubesResearch.ID.Secant
open GUCone.Approx

variable {a c d V : ℤ}

structure Chosen (a c d : ℤ) : Prop where
  odd : Odd d
  split : d%3=1
  left : d ≡ -2+9*a^4 [ZMOD 27*a^3]
  right : d ≡ 2 [ZMOD c^3]
  unit : IsCoprime (3*a*c) d

theorem select (ht : a*c≠0) (hc : IsCoprime (3*a) c)
    (ho : Odd (a*c)) (L : ℤ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ Chosen a c p := by
  have h₀ : IsCoprime (a*c) 2 := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨1,-k,by omega⟩
  have h₁ : IsCoprime (3*a) 2 := (show IsCoprime (3:ℤ) 2 from ⟨1,-1,rfl⟩).mul_left
    h₀.of_mul_left_left
  have h₂ : IsCoprime (27*a^3) (c^3) := by
    rw [show 27*a^3=(3*a)^3 by ring]
    exact hc.pow_left.pow_right
  obtain ⟨b,hb,hb'⟩ := crt h₂ (-2+9*a^4) 2
  let M := 27*a^3*c^3
  have hM : IsCoprime M b := by
    apply IsCoprime.mul_left
    · apply coprime_mod hb
      have hh : IsCoprime (3*a) (-2+9*a^4) := by
        rw [show -2+9*a^4= -(2:ℤ)+(3*a)*(3*a^3) by ring]
        exact h₁.neg_right.add_mul_left_right _
      rw [show 27*a^3=(3*a)^3 by ring]
      exact hh.pow_left
    · exact coprime_mod hb' h₀.of_mul_left_right.pow_left
  have hM' : M≠0 := by
    unfold M
    exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ (left_ne_zero_of_mul ht)))
      (pow_ne_zero _ (right_ne_zero_of_mul ht))
  have hu : IsCoprime b (M.natAbs:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact Int.isCoprime_iff_nat_coprime.mp hM.symm
  obtain ⟨p,hp,pp,eq⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max L.natAbs 3)
    (by omega) hu
  have he : (p:ℤ)≡b [ZMOD M] := eq.of_dvd (by simp)
  have hleft := (he.of_dvd (show 27*a^3∣M from dvd_mul_right _ _)).trans hb
  have hright := (he.of_dvd (show c^3∣M from dvd_mul_left _ _)).trans hb'
  have h₃ := hleft.of_dvd (show (3:ℤ)∣27*a^3 from ⟨9*a^3,by ring⟩)
  obtain ⟨k,hk⟩ := h₃.dvd
  have hodd : Odd (p:ℤ) := by
    exact_mod_cast pp.odd_of_ne_two (by omega)
  exact ⟨p,pp,by omega,hodd,by omega,hleft,hright,
    (coprime_mod he hM).of_isCoprime_of_dvd_left ⟨9*a^2*c^2,by unfold M;ring⟩⟩

theorem root {p : ℕ} (pp : p.Prime) (hs : (p:ℤ)%3=1) :
    ∃ V : ℤ, (p:ℤ)∣3*V^2-6*V+4 := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨u,ho⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3
    (by rw [Fintype.card_units,ZMod.card];omega)
  have h₃ : u^3=1 := by rw [←ho];exact pow_orderOf_eq_one _
  have he : (u:ZMod p)^3=1 := congrArg (fun q : (ZMod p)ˣ => (q:ZMod p)) h₃
  have hn : 1-(u:ZMod p)≠0 := by
    intro h
    have h₁ : u=1 := Units.ext (sub_eq_zero.mp h).symm
    simp [h₁] at ho
  let v : ZMod p := 2/(1-(u:ZMod p))
  have hv : v*(1-(u:ZMod p))=2 := div_mul_cancel₀ _ hn
  have hq : (u:ZMod p)^2+u+1=0 := by
    apply mul_right_cancel₀ hn
    linear_combination -he
  refine ⟨v.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination v^2*hq-(v*(1-(u:ZMod p))+2-3*v)*hv

#print axioms select
#print axioms root

end ThreeCubesResearch.ID.Secant
