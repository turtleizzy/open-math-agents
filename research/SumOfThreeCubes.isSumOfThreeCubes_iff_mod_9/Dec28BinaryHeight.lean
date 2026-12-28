import Dec28BinaryProgression

/-! The Archimedean restriction on any nonzero translate at either type of modulus. -/
namespace ThreeCubesResearch.BinaryRoot

variable {q r l b t n y z : ℤ}

theorem cube_bound (ne : y^3+z^3≠0) : 3*y^2 ≤ 4*|y^3+z^3| := by
  have e : y^3+z^3=(y+z)*(y^2-y*z+z^2) := by ring
  rw [e] at ne ⊢
  have h := Int.le_of_dvd (abs_pos.mpr ne)
    ((dvd_abs ..).mpr (dvd_mul_left (y^2-y*z+z^2) (y+z)))
  nlinarith only [sq_nonneg (y-2*z),h]

theorem large_shift (hq : 2≤|q|) (hr : 3*|q|≤|r|) (hl : l≠0) :
    |r|^3 ≤ 2*|basic q r + l*r^3| := by
  have hi : |r|≥6 := by omega
  have u : |q^2+q*r| ≤ |q|^2+|q| * |r| := by
    rw [←abs_pow,←abs_mul]
    exact abs_add_le ..
  have v : |basic q r| ≤ 3*|r|^2 := by
    have g := abs_sub (q^2+q*r) (r^2)
    rw [abs_pow] at g
    unfold basic
    have e : |q|≤|r| := by omega
    nlinarith only [g,u,pow_le_pow_left₀ (abs_nonneg q) e 2,
      mul_le_mul_of_nonneg_right e (abs_nonneg r)]
  have h := abs_sub (basic q r + l*r^3) (basic q r)
  rw [add_sub_cancel_left,abs_mul,abs_pow] at h
  have pos : 1 ≤ |l| := abs_pos.mpr hl
  nlinarith only [h,v,mul_le_mul_of_nonneg_right hi (sq_nonneg |r|),
    mul_le_mul_of_nonneg_right pos (pow_nonneg (abs_nonneg r) 3)]

theorem no_large_shift (hq : 2≤|q|) (hr : 3*|q|≤|r|) (hl : l≠0) (w : ℤ) :
    rem q r l ≠ w^3 := by
  intro hw
  have e := shift q r l
  rw [hw,←mul_pow] at e
  have c := cube_bound (y:=basic q r+l*r^3) (z:=r*w) (by
    rw [←e]
    refine mul_ne_zero (pow_ne_zero _ (abs_pos.mp (by omega))) ?_
    intro hz
    have z : q= -(3*r) := by omega
    have da : |q|=3*|r| := by rw [z,abs_neg,abs_mul];norm_num
    omega)
  rw [←e,abs_mul,abs_pow] at c
  have h := pow_le_pow_left₀ (by positivity) (large_shift hq hr hl) 2
  rw [mul_pow,sq_abs (basic q r+l*r^3)] at h
  have s : |q+3*r| ≤ 4*|r| := by
    have t : |q+3*r| ≤ |q|+3*|r| := by simpa [abs_mul] using abs_add_le q (3*r)
    omega
  have j := mul_le_mul_of_nonneg_left s (pow_nonneg (abs_nonneg q) 5)
  have k := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hr 5) (abs_nonneg r)
  have u : 0 < |q|^5*|r| := mul_pos (pow_pos (by omega) _) (by omega)
  nlinarith only [h,c,j,k,u]

#print axioms no_large_shift

end ThreeCubesResearch.BinaryRoot
