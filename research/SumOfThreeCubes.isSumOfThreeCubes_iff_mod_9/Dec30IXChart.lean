import Mathlib

/-! Two integral calculations for the internal cubic chart. -/
namespace ThreeCubesResearch.IX.Chart

/-- The cubic coefficient identity constrains the integer transition
parameter. The bound on c is included in the one strict estimate. -/
theorem saturation {t P a b c d : ℤ}
    (ht : t ≠ 0) (hp : 0 < P) (hcop : IsCoprime t P)
    (he : t*(a*t^2+b*t+c)=P^3*d)
    (hsize : |a| * |d|^3 + |b| * |d|^2 + |c| * |d| < P^3) :
    d = 0 ∧ c = -t*(b+t*a) := by
  have hd : t ∣ d := (hcop.pow_right (n:=3)).dvd_of_dvd_mul_left ⟨_,he.symm⟩
  have hd0 : d = 0 := by
    by_contra h
    have h1 : |t| ≤ |d| := by
      obtain ⟨q,hq⟩ := hd
      have hq0 : q ≠ 0 := by intro hz; rw [hz,mul_zero] at hq; exact h hq
      rw [hq,abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (by
        have := abs_pos.mpr hq0
        omega)
    have h2 : P^3 ≤ |P^3*d| := by
      rw [abs_mul,abs_pow,abs_of_pos hp]
      exact le_mul_of_one_le_right (by positivity) (by
        have := abs_pos.mpr h
        omega)
    have h3 : |t*(a*t^2+b*t+c)| ≤ |a| * |t|^3 + |b| * |t|^2 + |c| * |t| := by
      rw [show t*(a*t^2+b*t+c)=a*t^3+b*t^2+c*t by ring]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_pow,abs_pow]
      exact le_of_eq (abs_mul c t)
    rw [he] at h3
    apply (not_le.mpr hsize) (h2.trans (h3.trans ?_))
    gcongr
  rw [hd0,mul_zero] at he
  have h4 := (mul_eq_zero.mp he).resolve_left ht
  exact ⟨hd0, by linarith only [h4]⟩

/-- This identity can be used in any quotient ring of local integers.
Consequently the two small coefficients b and t determine the angular
ratio to the full precision of the three displayed equalities. -/
theorem ratio {R : Type*} [CommRing R] {t x y s A B a b c : R}
    (ht : IsUnit t) (h0 : a = x*y*(A*x+B*y)) (h2 : c = x*B*s^2)
    (hs : s+t*y=0) (he : c = -t*(b+t*a)) :
    (b+t*a)*(A*x) = -(b+2*t*a)*(B*y) := by
  apply ht.mul_right_cancel
  rw [show s = -(t*y) by linear_combination hs] at h2
  linear_combination (A*x+B*y)*(he-h2) + t^2*B*y*h0

#print axioms saturation
#print axioms ratio

end ThreeCubesResearch.IX.Chart
