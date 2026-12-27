import Mathlib

/-! A cubic congruence for the sum of two divisors on a three-cubes row. -/
namespace ThreeCubesResearch.ID.Divisor

def Q (s z : ℤ) : ℤ := s^2 - 2*s*z + 3*z^2
def R (s z : ℤ) : ℤ := s^3 - 4*s^2*z + 6*s*z^2 - 6*z^3
def P (s z : ℤ) : ℤ := 3*(3*z-s)*Q s z
def factor (s z x : ℤ) : ℤ := P s z + 3*s^2*(s+z-3*x)

theorem sum (s z x : ℤ) :
    factor s z x + factor s z (s-x) + 9*R s z = 0 := by
  unfold factor P Q R
  ring

theorem product (s z x : ℤ) :
    factor s z x * factor s z (s-x) =
      27*((Q s z)^3 - (x^3+(s-x)^3+z^3)*s^3) := by
  unfold factor P Q
  ring

theorem residue (s z x : ℤ) : s^2 ∣ factor s z x - P s z :=
  ⟨3*(s+z-3*x),by unfold factor; ring⟩

variable {n s z D L : ℤ}

theorem coprime (hc : IsCoprime s (3*z)) (hd : s^2 ∣ D-P s z) :
    IsCoprime s D := by
  obtain ⟨t,ht⟩ := hd
  have he : D = (3*z)^3 + (s*t-3*s^2+15*s*z-27*z^2)*s := by
    unfold P Q at ht
    linear_combination ht
  rw [he]
  exact (hc.pow_right).add_mul_right_right _

theorem defect (hp : D*L = 27*((Q s z)^3-n*s^3)) {t : ℤ}
    (ht : D-P s z = s^2*t) :
    D*(D+L+9*R s z) =
      s^3 * (s*(t^2+3*(s-2*z)*t+9*(s^2-s*z+z^2)) + 27*(z^3-n)) := by
  rw [mul_add,mul_add,hp,sub_eq_iff_eq_add.mp ht]
  unfold P Q R
  ring

/-- The product condition and a residue modulo a square force a congruence
modulo the cube. No cube-root condition on z is needed. -/
theorem cube (hc : IsCoprime s (3*z)) (hp : D*L = 27*((Q s z)^3-n*s^3))
    (hd : s^2 ∣ D-P s z) : s^3 ∣ D+L+9*R s z := by
  apply (coprime hc hd).pow_left.dvd_of_dvd_mul_left
  obtain ⟨t,ht⟩ := hd
  exact ⟨_,defect hp ht⟩

/-- For every common divisor m of s and n-z³ one gains a further factor m. -/
theorem gain (hc : IsCoprime s (3*z)) (hp : D*L = 27*((Q s z)^3-n*s^3))
    (hd : s^2 ∣ D-P s z) {m : ℤ} (hs : m ∣ s) (hz : m ∣ n-z^3) :
    s^3*m ∣ D+L+9*R s z := by
  have h := coprime hc hd
  apply (h.pow_left.mul_left (h.of_isCoprime_of_dvd_left hs)).dvd_of_dvd_mul_left
  obtain ⟨t,ht⟩ := hd
  rw [defect hp ht]
  apply mul_dvd_mul (dvd_refl _)
  apply dvd_add (dvd_mul_of_dvd_left hs _)
  apply dvd_mul_of_dvd_right
  rw [← neg_sub]
  exact dvd_neg.mpr hz

theorem fourth (hc : IsCoprime s (3*z)) (hz : s ∣ n-z^3)
    (hp : D*L = 27*((Q s z)^3-n*s^3)) (hd : s^2 ∣ D-P s z) :
    s^4 ∣ D+L+9*R s z := by
  rw [show s^4=s^3*s by ring]
  exact gain hc hp hd (dvd_refl _) hz

#print axioms sum
#print axioms product
#print axioms residue
#print axioms coprime
#print axioms defect
#print axioms cube
#print axioms gain
#print axioms fourth

end ThreeCubesResearch.ID.Divisor
