import Dec30QCNormPrime
import Mathlib.FieldTheory.Finite.Basic

/-! A split prime cube is forced by the discriminant identity. -/
namespace ThreeCubesResearch.QC

namespace Norm

theorem split {p : ℕ} {a b : ℤ} (hp : Nat.Prime p) (h₃ : p ≠ 3)
    (hc : IsCoprime a b) (hd : (p:ℤ) ∣ D a b) : p % 3 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨ha,hb,_⟩ := primitive hp' hc hd
  have ha' : (a:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hp'.coprime_iff_not_dvd.mp ha
  have hb' : (b:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hp'.coprime_iff_not_dvd.mp hb
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  unfold D at h
  push_cast at h
  let t := (a:ZMod p)/b
  have h₁ : t^2+t+1 = 0 := by
    unfold t
    field_simp
    linear_combination h
  have h₂ : t ≠ 1 := by
    intro e
    have h₀ : (3:ZMod p) ≠ 0 := by
      exact_mod_cast (show ((3:ℕ):ZMod p) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
        exact h₃)
    rw [e] at h₁
    exact h₀ (by linear_combination h₁)
  have ht : t^3 = 1 := by linear_combination (t-1)*h₁
  have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one
    (show t ≠ 0 from div_ne_zero ha' hb'))
  rw [orderOf_eq_prime ht h₂] at ho
  have := hp.two_le
  omega

theorem cube {p : ℕ} {a b n s : ℤ} (hp : Nat.Prime p) (h₃ : p ≠ 3)
    (hc : IsCoprime a b) (hd : (p:ℤ) ∣ D a b)
    (h : s^3*(a+2*b)*D a b^3 = 27*a^2*(a+b)^3*E a b*n) :
    (p:ℤ)^3 ∣ n := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨ha,hb,hs⟩ := primitive hp' hc hd
  have h₀ : IsCoprime (p:ℤ) 3 := by
    apply hp'.coprime_iff_not_dvd.mpr
    exact_mod_cast (show ¬p ∣ 3 by rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_three];exact h₃)
  have h₁ : IsCoprime (p:ℤ) (E a b) := by
    apply hp'.coprime_iff_not_dvd.mpr
    intro he
    apply hp'.coprime_iff_not_dvd.mp ((h₀.mul_right ha).mul_right hb)
    rw [show 3*a*b=2*D a b-E a b by unfold D E;ring]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) he
  have h₂ : IsCoprime ((p:ℤ)^3) (27*a^2*(a+b)^3*E a b) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact (((h₀.pow_right.mul_right ha.pow_right).mul_right hs.pow_right).mul_right h₁).pow_left
  apply h₂.dvd_of_dvd_mul_left
  rw [← h]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 3) _

#print axioms split
#print axioms cube

end Norm

end ThreeCubesResearch.QC
