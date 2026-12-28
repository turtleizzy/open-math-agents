import Dec27CRBinaryPower

/-! A large input r is incompatible with the upper bound for one
coordinate, even after adding an arbitrary multiple of r³. -/
namespace ThreeCubesResearch.BinaryRoot

variable {q r l y z : ℤ}

private theorem basic_large (hq : 2≤|q|) (hr : 3*|q|≤|r|)
    (l : ℤ) : |r|^2 ≤ 2*|basic q r + l*r^3| := by
  have hl : |r|≥6 := by omega
  have b : |r|^2 + 2*(|q|^2+|q| * |r|) ≤ 2*|r|^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hr 2,
      mul_le_mul_of_nonneg_right hr (abs_nonneg r)]
  have t : |q^2+q*r|≤|q|^2+|q| * |r| := by
    rw [←abs_pow,←abs_mul]
    exact abs_add_le ..
  have low : |r|^2≤2*|basic q r| := by
    have g := neg_le_abs (basic q r)
    have h := le_abs_self (q^2+q*r)
    unfold basic at *
    rw [sq_abs] at b ⊢
    linarith only [g,h,t,b]
  by_cases zero : l=0
  · simpa [zero] using low
  have gg : 2*|basic q r|≤3*|r|^2 := by
    have h := abs_sub (q^2+q*r) (r^2)
    rw [abs_pow] at h
    unfold basic
    linarith only [t,b,h]
  have h : 1≤|l| := abs_pos.mpr zero
  have t' := abs_sub (basic q r + l*r^3) (basic q r)
  rw [add_sub_cancel_left,abs_mul,abs_pow] at t'
  nlinarith only [gg,t',mul_le_mul_of_nonneg_right h (pow_nonneg (abs_nonneg r) 3),
    mul_le_mul_of_nonneg_right hl (sq_nonneg |r|)]

theorem short_input (hq : 2≤|q|)
    (h : 3*(basic q r + l*r^3)^2≤4*|q|^2*(|q|+3*|r|)) : |r|<3*|q| := by
  by_contra! hr
  have t := pow_le_pow_left₀ (sq_nonneg |r|) (basic_large hq hr l) 2
  rw [mul_pow,sq_abs (basic q r+l*r^3)] at t
  have hl : |r|≥6 := by omega
  have hh : |q|+3*|r|≤4*|r| := by omega
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2) (abs_nonneg r)
  have g := mul_le_mul_of_nonneg_left hh (sq_nonneg |q|)
  have k := mul_le_mul_of_nonneg_right hl (pow_nonneg (abs_nonneg r) 3)
  have p : 0 < |r|^3 := pow_pos (by omega) _
  nlinarith only [t,h,f,g,k,p]

theorem inert_small (hp : Prime q) (hi : q.natAbs%3=2) (hr : ¬q∣r)
    (e : q^5*(q+3*r)= (basic q r+l*r^3)^3 + z^3) :
    |q|=2 ∧ |r|≤5 ∧ |basic q r+l*r^3|≤9 ∧ |z|≤9 := by
  obtain ⟨e1,e2,e3⟩ := inert_bounds hp hi hr e
  have heq : (q.natAbs:ℤ)=|q| := Int.natCast_natAbs q
  have hq : 2≤|q| := by omega
  have h := short_input hq e2
  have hz : |q|=2 := by
    by_contra ne
    have gt : 4≤|q| := by omega
    have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide) gt 3) (abs_nonneg q)
    nlinarith only [e1,h,t,hq]
  have hh : |r|≤5 := by omega
  rw [hz] at e2 e3
  refine ⟨hz,hh,?_,?_⟩
  · by_contra! hx
    have g := pow_le_pow_left₀ (by decide) (show 10≤|basic q r+l*r^3| by omega) 2
    rw [sq_abs] at g
    linarith
  · by_contra! hx
    have g := pow_le_pow_left₀ (by decide) (show 10≤|z| by omega) 2
    rw [sq_abs] at g
    linarith

#print axioms short_input
#print axioms inert_small
end ThreeCubesResearch.BinaryRoot
