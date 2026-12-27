import Mathlib

/-! A local obstruction for a weighted sum of two cubes. -/
namespace ThreeCubesResearch.ID.Twist.Residue

variable {p : ℕ} [Fact p.Prime] {n u v z g : ℤ} {D : ℚ}

omit [Fact p.Prime] in
private theorem unit_val (hu : ¬ (p : ℤ) ∣ u) : padicValRat p (u:ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hu, Nat.cast_zero]

omit [Fact p.Prime] in
private theorem unit_ne (hu : ¬ (p : ℤ) ∣ u) : (u : ℚ) ≠ 0 := by
  exact_mod_cast (show u ≠ 0 by intro h; exact hu (h ▸ dvd_zero _))

private theorem twice_val (hn : (n:ℚ) ≠ 0) (hv : ¬ (p:ℤ) ∣ v) (hd : D ≠ 0) :
    padicValRat p ((v:ℚ) * (n:ℚ)^2 * D^3) =
      2 * padicValRat p (n:ℚ) + 3 * padicValRat p D := by
  rw [padicValRat.mul (mul_ne_zero (unit_ne hv) (pow_ne_zero 2 hn)) (pow_ne_zero 3 hd),
    padicValRat.mul (unit_ne hv) (pow_ne_zero 2 hn), unit_val hv,
    padicValRat.pow, padicValRat.pow]
  norm_num

theorem balance (hn : padicValInt p n % 3 ≠ 0)
    (hu : ¬ (p:ℤ) ∣ u) (hv : ¬ (p:ℤ) ∣ v)
    (he : (n:ℚ) * g = (u:ℚ)*z^3 + (v:ℚ)*(n:ℚ)^2*D^3) :
    (p:ℤ) ∣ z ∧ (p:ℤ) ∣ g := by
  have hpn : (p:ℤ) ∣ n := by
    by_contra h
    rw [padicValInt.eq_zero_of_not_dvd h] at hn
    contradiction
  have hn0 : (n:ℚ) ≠ 0 := by
    have : n ≠ 0 := by
      intro h; rw [h,padicValInt.zero] at hn; contradiction
    exact_mod_cast this
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  constructor
  · by_contra hz
    have hdiff : ¬ (p:ℤ) ∣ n*g - u*z^3 := by
      intro h
      have h' := (dvd_sub_right (dvd_mul_of_dvd_left hpn g)).mp h
      exact hz (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h').resolve_left hu))
    have he' : ((n*g-u*z^3:ℤ):ℚ) = (v:ℚ)*(n:ℚ)^2*D^3 := by
      push_cast
      linear_combination he
    have hd : D ≠ 0 := by
      intro h
      exact unit_ne hdiff (by rw [he',h]; ring)
    have hv' := unit_val hdiff
    rw [he',twice_val hn0 hv hd,padicValRat.of_int] at hv'
    omega
  · by_contra hg
    have hg0 := unit_ne hg
    have hleft : (n:ℚ)*g ≠ 0 := mul_ne_zero hn0 hg0
    have hval : padicValRat p ((u:ℚ)*z^3 + (v:ℚ)*(n:ℚ)^2*D^3) = (padicValInt p n:ℤ) := by
      rw [← he,padicValRat.mul hn0 hg0,unit_val hg,add_zero,padicValRat.of_int]
    by_cases hz : (z:ℚ) = 0
    · have hd : D ≠ 0 := by
        intro h
        exact hleft (by rw [he,hz,h]; ring)
      rw [hz,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_add,
        twice_val hn0 hv hd,padicValRat.of_int] at hval
      omega
    have h₁ : padicValRat p ((u:ℚ)*z^3) = 3 * padicValRat p (z:ℚ) := by
      rw [padicValRat.mul (unit_ne hu) (pow_ne_zero 3 hz),unit_val hu,padicValRat.pow]
      norm_num
    by_cases hd : D = 0
    · rw [hd,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,add_zero,h₁] at hval
      omega
    have h₂ := twice_val hn0 hv hd
    rw [padicValRat.of_int] at h₂
    rw [he] at hleft
    have hmin := padicValRat.add_eq_min (p:=p) hleft
      (mul_ne_zero (unit_ne hu) (pow_ne_zero 3 hz))
      (mul_ne_zero (mul_ne_zero (unit_ne hv) (pow_ne_zero 2 hn0)) (pow_ne_zero 3 hd))
      (by rw [h₁,h₂]; omega)
    rw [hmin,h₁,h₂] at hval
    omega

#print axioms balance

end ThreeCubesResearch.ID.Twist.Residue
