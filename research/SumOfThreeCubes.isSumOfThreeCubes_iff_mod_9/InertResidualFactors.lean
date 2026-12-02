import EisensteinCube
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp

/-! Integer factors of a primitive two-cube representation whose coefficient
is a power of one prime congruent to 2 modulo 3. -/

namespace ThreeCubesResearch.InertResidualFactors
open EisensteinCube

def Q (a b : ℤ) := a^2-a*b+b^2

theorem cube_of_coprime {a b u : ℤ} (h : IsCoprime a b) (e : a*b=u^3) :
    ∃ v : ℤ, a=v^3 := by
  obtain ⟨v,c,hc⟩ := exists_associated_pow_of_mul_eq_pow' h e
  rcases Int.units_eq_one_or c with rfl|rfl
  · exact ⟨v,by simpa using hc.symm⟩
  · exact ⟨-v,by rw [(show Odd 3 by decide).neg_pow]; simpa using hc.symm⟩

theorem three_factors {a b c t k : ℤ} (hk : k≠0)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (div : k∣c) (e : a*b*c=k*t^3) :
    ∃ x y h : ℤ, a=x^3 ∧ b=y^3 ∧ c=k*h^3 ∧ t=x*y*h := by
  obtain ⟨v,hv⟩ := div
  have av := ac.of_isCoprime_of_dvd_right (show v∣c from ⟨k,by rw [hv];ring⟩)
  have bv := bc.of_isCoprime_of_dvd_right (show v∣c from ⟨k,by rw [hv];ring⟩)
  have e' : a*b*v=t^3 := by
    apply mul_left_cancel₀ hk
    rw [hv] at e; linear_combination e
  obtain ⟨x,hx⟩ := cube_of_coprime (ab.mul_right av) (show a*(b*v)=t^3 by linear_combination e')
  obtain ⟨y,hy⟩ := cube_of_coprime (ab.symm.mul_right bv) (show b*(a*v)=t^3 by linear_combination e')
  obtain ⟨h,hh⟩ := cube_of_coprime (av.symm.mul_right bv.symm) (show v*(a*b)=t^3 by linear_combination e')
  refine ⟨x,y,h,hx,hy,by rw [hv,hh],?_⟩
  apply (show Odd 3 by decide).pow_injective
  rw [hx,hy,hh] at e'; linear_combination -e'

theorem one_factor {p a b c : ℤ} (hp : Prime p) {e : ℕ}
    (ac : IsCoprime a c) (bc : IsCoprime b c) (ab : IsCoprime a b)
    (div : p^e∣a*b*c) : p^e∣a ∨ p^e∣b ∨ p^e∣c := by
  by_cases ha : p∣a
  · have nb : ¬p∣b := fun hb => hp.not_isUnit (ab.isUnit_of_dvd' ha hb)
    have nc : ¬p∣c := fun hc => hp.not_isUnit (ac.isUnit_of_dvd' ha hc)
    exact Or.inl (((hp.coprime_iff_not_dvd.2 nb).mul_right (hp.coprime_iff_not_dvd.2 nc)).pow_left.dvd_of_dvd_mul_right (by simpa [mul_assoc] using div))
  · have d : p^e∣b*c := (hp.coprime_iff_not_dvd.2 ha).pow_left.dvd_of_dvd_mul_left (by simpa [mul_assoc] using div)
    by_cases hb : p∣b
    · have nc : ¬p∣c := fun hc => hp.not_isUnit (bc.isUnit_of_dvd' hb hc)
      exact Or.inr (Or.inl ((hp.coprime_iff_not_dvd.2 nc).pow_left.dvd_of_dvd_mul_right d))
    · exact Or.inr (Or.inr ((hp.coprime_iff_not_dvd.2 hb).pow_left.dvd_of_dvd_mul_left d))

theorem inert_coprime {p : ℕ} (hp : p.Prime) (modp : p%3=2)
    {a b : ℤ} (cop : IsCoprime a b) : IsCoprime (p:ℤ) (Q a b) := by
  let : Fact p.Prime := ⟨hp⟩
  apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2
  intro dv
  have eqn : (a:ZMod p)^2-a*b+b^2=0 := by
    simpa [Q] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 dv
  have b0 : (b:ZMod p)≠0 := by
    intro eb
    have ea : (a:ZMod p)=0 := by simpa [eb] using eqn
    obtain ⟨s,t,h⟩ := cop
    have h' := congrArg (fun n : ℤ => (n:ZMod p)) h
    push_cast at h'; simp [ea,eb] at h'
  let w := -(a:ZMod p)/(b:ZMod p)
  have poly : w^2+w+1=0 := by dsimp [w]; field_simp; linear_combination eqn
  have cube : w^3=1 := by linear_combination (w-1)*poly
  have nz : w≠0 := by intro e; simp [e] at cube
  have ne : w≠1 := by
    intro eq
    rw [eq] at poly
    have z : ((3:ℤ):ZMod p)=0 := by push_cast;linear_combination poly
    have div3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).1 z
    have dv3 : p∣3 := by exact_mod_cast div3
    rcases (Nat.dvd_prime Nat.prime_three).mp dv3 with h|h <;> omega
  have ord := ZMod.orderOf_dvd_card_sub_one nz
  rw [orderOf_eq_prime cube ne] at ord
  have := hp.two_le
  omega

theorem sum_coprime {a b : ℤ} (hab : IsCoprime a b) (h3 : ¬3∣a+b) :
    IsCoprime (a+b) (Q a b) := by
  obtain ⟨s,t,h⟩ := hab
  have hb : IsCoprime (a+b) b := ⟨s,t-s,by linear_combination h⟩
  have H := (Int.prime_three.coprime_iff_not_dvd.2 h3).symm.mul_right (hb.pow_right (n:=2))
  obtain ⟨j,k,hk⟩ := H
  exact ⟨j-k*(a-2*b),k,by unfold Q; linear_combination hk⟩

theorem split_coprime_coefficient {m a b u : ℤ} (nz : m≠0)
    (mq : IsCoprime m (Q a b)) (hab : IsCoprime a b) (h3 : ¬3∣a+b)
    (eq : a^3+b^3=m*u^3) : ∃ t w : ℤ, a+b=m*t^3 ∧ Q a b=w^3 ∧ u=t*w := by
  have F : (a+b)*Q a b=m*u^3 := by unfold Q; linear_combination eq
  have cop := sum_coprime hab h3
  have div : m∣a+b := mq.dvd_of_dvd_mul_right ⟨u^3,F⟩
  obtain ⟨V,hV⟩ := div
  have E : V*Q a b=u^3 := by
    apply mul_left_cancel₀ nz
    rw [hV] at F; linear_combination F
  have VC := cop.of_isCoprime_of_dvd_left (show V∣a+b from ⟨m,by rw [hV];ring⟩)
  obtain ⟨t,ht⟩ := cube_of_coprime VC E
  obtain ⟨w,hw⟩ := cube_of_coprime VC.symm (show Q a b*V=u^3 by linear_combination E)
  refine ⟨t,w,by rw [hV,ht],hw,?_⟩
  apply (show Odd 3 by decide).pow_injective
  rw [ht,hw] at E; linear_combination -E

theorem split_sum_norm {p : ℕ} (hp : p.Prime) (pm : p%3=2) {e : ℕ} {a b u : ℤ}
    (hab : IsCoprime a b) (h3 : ¬3∣a+b) (eq : a^3+b^3=(p:ℤ)^e*u^3) :
    ∃ t w : ℤ, a+b=(p:ℤ)^e*t^3 ∧ Q a b=w^3 ∧ u=t*w := by
  exact split_coprime_coefficient (pow_ne_zero e (by exact_mod_cast hp.ne_zero))
    (inert_coprime hp pm hab).pow_left hab h3 eq

end ThreeCubesResearch.InertResidualFactors
