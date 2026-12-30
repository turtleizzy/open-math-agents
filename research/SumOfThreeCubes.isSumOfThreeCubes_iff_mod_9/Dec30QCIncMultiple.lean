import Dec30QCIncPrimitive

/-! The integer h is divisible by the third input at every cube-free integral return. -/
namespace ThreeCubesResearch.QC

namespace Center

variable {n p q h s y u : ℤ}

private theorem common_bracket {r : ℤ} (hr : Prime r) (hi : Inc n p q h s y u)
    (hc : IsCoprime p q) (hq : r ∣ q) (ht : r ∣ 2*p^2+3*h) :
    r ∣ bracket p q h y u := by
  have hn : r ∣ n := by
    rw [show n=q^3-p*(2*p^2+3*h) by linear_combination -hi.level]
    exact dvd_sub (dvd_pow hq (by decide : 3 ≠ 0)) (dvd_mul_of_dvd_right ht _)
  have hs : r ∣ s := by
    have h₀ : IsCoprime r (p^2+h) := by
      apply hr.coprime_iff_not_dvd.mpr
      intro hh
      have hp : r ∣ p^2 := by
        rw [show p^2=3*(p^2+h)-(2*p^2+3*h) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hh _) ht
      exact hr.not_isUnit (hc.isUnit_of_dvd' (hr.dvd_of_dvd_pow hp) hq)
    apply h₀.dvd_of_dvd_mul_left
    rw [show (p^2+h)*s=n-q^2*u by linear_combination hi.third]
    exact dvd_sub hn (dvd_mul_of_dvd_left (dvd_pow hq (by decide : 2 ≠ 0)) _)
  have hu : r ∣ u := by
    apply hr.dvd_of_dvd_pow (n:=3)
    rw [show u^3=n-s*(s^2-3*s*y+3*y^2) by linear_combination -hi.surface]
    exact dvd_sub hn (dvd_mul_of_dvd_left hs _)
  unfold bracket
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _)
    (dvd_mul_of_dvd_right hu _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _)

theorem divide (hf : Free n) (hi : Inc n p q h s y u) (hq : q ≠ 0) : q ∣ h := by
  let v : ℚ := (h:ℚ)/q
  let a := v.num
  let b : ℤ := v.den
  have hc : IsCoprime a b := v.isCoprime_num_den
  have he : a*q=b*h := by
    have h₀ : (a:ℚ)/(b:ℚ)=(h:ℚ)/q := by
      unfold a b
      push_cast
      exact Rat.num_div_den v
    have hb : (b:ℚ) ≠ 0 := by unfold b;exact_mod_cast v.den_pos.ne'
    have e := (div_eq_div_iff hb (by exact_mod_cast hq : (q:ℚ) ≠ 0)).mp h₀
    rw [mul_comm (h:ℚ)] at e
    exact_mod_cast e
  have ht : a^2*(2*p^2+3*h)=b^2*bracket p q h y u := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hq)
    calc
      _ = (a*q)^2*(2*p^2+3*h) := by ring
      _ = b^2*(h^2*(2*p^2+3*h)) := by rw [he];ring
      _ = _ := by rw [identity hi];ring
  have hb : v.den = 1 := by
    by_contra h₀
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h₀
    have hd' : (r:ℤ) ∣ b := Int.natCast_dvd_natCast.mpr hd
    have hp' := Nat.prime_iff_prime_int.mp hr
    have ha := hp'.coprime_iff_not_dvd.mpr
      (show ¬(r:ℤ)∣a from fun h₁ => hp'.not_isUnit (hc.isUnit_of_dvd' h₁ hd'))
    have hq' : (r:ℤ) ∣ q := ha.dvd_of_dvd_mul_left (by
      rw [he];exact dvd_mul_of_dvd_left hd' _)
    have ht' : (r:ℤ) ∣ 2*p^2+3*h := ha.pow_right.dvd_of_dvd_mul_left (by
      rw [ht];exact dvd_mul_of_dvd_left (dvd_pow hd' (by decide : 2 ≠ 0)) _)
    have hu := common_bracket hp' hi (coprime hf hi) hq' ht'
    have ht₃ : (r:ℤ)^3 ∣ 2*p^2+3*h := ha.pow.dvd_of_dvd_mul_left (by
      rw [ht,pow_succ (r:ℤ) 2]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hd' 2) hu)
    apply hf r hr
    rw [show n=q^3-p*(2*p^2+3*h) by linear_combination -hi.level]
    exact dvd_sub (pow_dvd_pow_of_dvd hq' 3) (dvd_mul_of_dvd_right ht₃ _)
  rw [show b=1 by unfold b;rw [hb];rfl,one_mul,mul_comm a] at he
  exact ⟨a,he.symm⟩

#print axioms divide

end Center

end ThreeCubesResearch.QC
