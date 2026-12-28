import Dec28BinaryHeight

/-! Exclude the exceptional value minus one for the numerator by a gap between consecutive cubes. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n q b t r l : ℤ}

theorem diff_bounds (hb : 4≤|b|) (hq : 64*|b|<q) (hn : |n|<q) :
    0 < |n+b^3*(5*q^3-3*q-1)| ∧
    |n+b^3*(5*q^3-3*q-1)| ≤ 6*|b|^3*q^3 := by
  have h : (2:ℤ)≤q := by omega
  have v : q ≤ q^3 := le_self_pow₀ (by omega) (by decide)
  have a : q ≤ 5*q^3-3*q-1 := by omega
  have f : 5*q^3-3*q-1 ≤ 5*q^3 := by omega
  have v' : 1≤|b|^3 := one_le_pow₀ (by omega)
  have g : q ≤ |b^3*(5*q^3-3*q-1)| := by
    rw [abs_mul,abs_pow,abs_of_pos (show 0<5*q^3-3*q-1 by omega)]
    exact le_trans a (le_mul_of_one_le_left (by omega) v')
  constructor
  · apply abs_pos.mpr
    intro e
    rw [show b^3*(5*q^3-3*q-1) = -n by omega,abs_neg] at g
    omega
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_pow,abs_of_pos (show 0<5*q^3-3*q-1 by omega)]
  nlinarith only [hn,v,mul_le_mul_of_nonneg_left f (show 0≤|b|^3 by omega),
    mul_le_mul_of_nonneg_right v' (show 0≤q^3 by omega)]

theorem minus_one_impossible (hb : 4≤|b|) (hq : 64*|b|<q) (hn : |n|<q)
    (t : ℤ) : n ≠ t^3+b^3*q^5*(q+3*(-1)) := by
  intro he
  have v : 4≤q := by omega
  obtain ⟨pos,bd⟩ := diff_bounds hb hq hn
  have e : (b*(q^2-q-1))^3+t^3=n+b^3*(5*q^3-3*q-1) := by
    linear_combination -he
  rw [←e] at pos
  have c := cube_bound (abs_pos.mp pos)
  rw [e,mul_pow] at c
  have a : q^2 ≤ 2*(q^2-q-1) := by nlinarith only [v,sq_nonneg (q-2)]
  have h := pow_le_pow_left₀ (sq_nonneg q) a 2
  have big := mul_le_mul_of_nonneg_left h (sq_nonneg |b|)
  have j := mul_lt_mul_of_pos_right hq (show 0 < |b|^2*q^3 by positivity)
  rw [←sq_abs b] at c
  nlinarith only [big,c,bd,j]

#print axioms minus_one_impossible

end ThreeCubesResearch.BinaryRoot
