import Dec27IDDivisorPoint
import Dec27IDDivisorDyadic

/-! A criterion using two positive factors within a ratio of two. -/
namespace ThreeCubesResearch.ID.Divisor

def row (s z x : ℤ) : ℤ := 3*z^2*(s-z)+s^2*(x-2*z)

theorem factor_row (s z x : ℤ) : factor s z x = -9*row s z x := by
  unfold row factor P Q
  ring

theorem row_sum (s z x : ℤ) : row s z x + row s z (s-x) = R s z := by
  unfold row R
  ring

theorem row_product (s z x : ℤ) : 3*row s z x*row s z (s-x) =
    (Q s z)^3 - (x^3+(s-x)^3+z^3)*s^3 := by
  unfold row Q
  ring

variable {n s z d l : ℤ}

theorem lift_pair (hp : 3*d*l = (Q s z)^3-n*s^3)
    (hd : s^2 ∣ d-3*z^2*(s-z)) :
    (-9*d)*(-9*l) = 27*((Q s z)^3-n*s^3) ∧ s^2 ∣ (-9*d)-P s z := by
  obtain ⟨t,ht⟩ := hd
  constructor
  · linear_combination 27*hp
  · refine ⟨3*s-15*z-9*t,?_⟩
    unfold P Q
    linear_combination -9*ht

theorem pair_cube (hc : IsCoprime s (3*z))
    (hp : 3*d*l = (Q s z)^3-n*s^3) (hd : s^2 ∣ d-3*z^2*(s-z)) :
    s^3 ∣ R s z-(d+l) := by
  obtain ⟨h1,h2⟩ := lift_pair hp hd
  have h9 : IsCoprime (s^3) (9:ℤ) := by
    have h : IsCoprime s (3:ℤ) := hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
    rw [show (9:ℤ) = 3^2 by decide]
    exact h.pow_left.pow_right
  apply h9.dvd_of_dvd_mul_left
  rw [show 9*(R s z-(d+l)) = -9*d + -9*l + 9*R s z by ring]
  exact cube hc h1 h2

theorem capture (hs : -s < z) (hz : z < 0) (hlo : -s^2 ≤ n) (hhi : 4*n ≤ s^3)
    (hp : 3*d*l = (Q s z)^3-n*s^3)
    (hd : 0 < d) (hl : 0 < l) (hd' : d ≤ 2*l) (hl' : l ≤ 2*d)
    (hg : s^3 ∣ R s z-(d+l)) : d+l = R s z := by
  have hb : |R s z-(d+l)| < s^3 := by
    simpa only [neg_neg] using
      window (show 0 < -z by omega) (show -z < s by omega) hlo hhi
        (show 3*d*l = (Q s (- -z))^3-n*s^3 by simpa only [neg_neg]) hd hl hd' hl'
  have h : (R s z-(d+l)).natAbs < (s^3).natAbs := by
    have hs0 : 0 < s := by omega
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_pos (show 0 < s^3 by positivity)]
    exact hb
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hg h)).symm

/-- A pair of positive factors of comparable size in one residue class
gives a solution with the original z and the original pair sum s. -/
theorem from_pair (hs : -s < z) (hz : z < 0) (hlo : -s^2 ≤ n) (hhi : 4*n ≤ s^3)
    (hc : IsCoprime s (3*z)) (hp : 3*d*l = (Q s z)^3-n*s^3)
    (hd : 0 < d) (hl : 0 < l) (hd' : d ≤ 2*l) (hl' : l ≤ 2*d)
    (hr : s^2 ∣ d-3*z^2*(s-z)) :
    ∃ x : ℤ, x^3+(s-x)^3+z^3=n ∧ d = row s z x ∧ l = row s z (s-x) := by
  have he := capture hs hz hlo hhi hp hd hl hd' hl' (pair_cube hc hp hr)
  obtain ⟨hp',hr'⟩ := lift_pair hp hr
  obtain ⟨x,hx,h1,h2⟩ := point (show s ≠ 0 by omega) hc hp' hr' (by linear_combination -9*he)
  rw [factor_row] at h1 h2
  exact ⟨x,hx,by omega,by omega⟩

theorem iff_pair (hs : -s < z) (hz : z < 0) (hlo : -s^2 ≤ n) (hhi : 4*n ≤ s^3)
    (hc : IsCoprime s (3*z)) :
    (∃ x : ℤ, x^3+(s-x)^3+z^3=n) ↔
    ∃ d l : ℤ, 3*d*l = (Q s z)^3-n*s^3 ∧ 0 < d ∧ 0 < l ∧
      d ≤ 2*l ∧ l ≤ 2*d ∧ s^2 ∣ d-3*z^2*(s-z) := by
  constructor
  · rintro ⟨x,hx⟩
    have hp := row_product s z x
    rw [hx] at hp
    obtain ⟨h1,h2,h3,h4⟩ := balanced (show 0 < s by omega) (show 0 < -z by omega) hhi
      (show 3*row s z x*row s z (s-x) = (Q s (- -z))^3-n*s^3 by
        simpa only [neg_neg] using hp)
      (by simpa only [neg_neg] using row_sum s z x)
    exact ⟨_,_,hp,h1,h2,h3.le,h4.le,x-2*z,by unfold row; ring⟩
  · rintro ⟨d,l,hp,hd,hl,hd',hl',hr⟩
    obtain ⟨x,hx,-⟩ := from_pair hs hz hlo hhi hc hp hd hl hd' hl' hr
    exact ⟨x,hx⟩

#print axioms factor_row
#print axioms row_sum
#print axioms row_product
#print axioms lift_pair
#print axioms pair_cube
#print axioms capture
#print axioms from_pair
#print axioms iff_pair

end ThreeCubesResearch.ID.Divisor
