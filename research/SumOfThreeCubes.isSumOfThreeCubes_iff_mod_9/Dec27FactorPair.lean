import Dec27FactorLower

/-! The determinant and the required congruence suffice to deduce the bound. -/

namespace ThreeCubesResearch.FactorLattice
open ID.Divisor ReciprocalPlane

variable {s z x d l n a b : ℤ}

theorem signs (hs : 8 ≤ s) (hz : -s < z) (hu : z < 0)
    (hn : n ≤ s^2) (h : x^3+(s-x)^3+z^3=n) :
    2*z ≤ -s ∧ 0 ≤ x ∧ x ≤ s := by
  have hs' : 0 < s := by omega
  have hv : 8*s^2 ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  constructor
  · by_contra he
    have h1 : (-2*z)^3 < s^3 :=
      pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have h2 : 0 ≤ s*(2*x-s)^2 := mul_nonneg hs'.le (sq_nonneg _)
    linarith only [h1,h2,h,hn,hv]
  · have h1 : (-z)^3 ≤ (s-1)^3 :=
      pow_le_pow_left₀ (by omega) (by omega) _
    have h2 : 0 < s*(x*(s-x)) := by
      linarith only [h1,hn,h,hs,sq_nonneg (s-1)]
    have hc := (mul_pos_iff_of_pos_left hs').mp h2
    rcases mul_pos_iff.mp hc with ⟨_,_⟩ | ⟨_,_⟩ <;> constructor <;> omega

theorem pair_bound (hs : 8 ≤ s) (hz : -s < z) (hu : z < 0)
    (hn : Noncube n) (hsize : |n| ≤ s^2) (hc : IsCoprime s (3*z))
    (hp : 3*d*l=(Q s z)^3-n*s^3) (hd : 0 < d) (hl : 0 < l)
    (hd' : d ≤ 2*l) (hl' : l ≤ 2*d) (hr : s^2 ∣ d-3*z^2*(s-z))
    (hw : d ∣ s*a-Q s z*b) (hv : a≠0 ∨ b≠0) :
    s^4 ≤ 244*|n| * (|a|+|b|)^3 := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hsize
  have hn4 : 4*n ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  obtain ⟨x,h,hdx,_⟩ := from_pair hz hu hlo hn4 hc hp hd hl hd' hl' hr
  obtain ⟨hz',hx,hy⟩ := signs hs hz hu hhi h
  rw [hdx] at hw
  exact root_bound (by omega) hz.le hz' hx hy hn h hc hw hv

#print axioms pair_bound

end ThreeCubesResearch.FactorLattice
