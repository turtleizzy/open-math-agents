import Dec27IDTraceSmall

/-! Centered coordinates on both sides of a transfer. -/
namespace ThreeCubesResearch.IDTraceNorm

def P (x y : ℤ) := x*y*(x+y)
def R (t x y : ℤ) := t^3+2*t*q x y-P x y

theorem center (t x y : ℤ) : F (t+x) (t+y) (t-x-y)=3*R t x y := by
  unfold F R q P; ring

variable {x y t : ℤ}

theorem span (w : |R t x y| ≤ |t|^3) (p : 0<q x y) :
    27*|t|^2 ≤ q x y ∧ 2*|t| * q x y ≤ |P x y| ∧ 3*|P x y| ≤ 8*|t| * q x y := by
  have e : R t x y+P x y=t*(t^2+2*q x y) := by unfold R; ring
  have d : 2*|t| * q x y ≤ |P x y| := by
    have b := abs_add_le (R t x y) (P x y)
    rw [e,abs_mul,abs_of_nonneg (by positivity : 0≤t^2+2*q x y)] at b
    rw [pow_succ |t| 2,sq_abs] at w
    linarith
  have h : 27*|t|^2 ≤ q x y := by
    have a := pow_le_pow_left₀ (by positivity) d 2
    rw [sq_abs (P x y)] at a
    have g : 27*(P x y)^2 ≤ 4*(q x y)^3 := by
      have l := sq_nonneg ((x-y)*(x+2*y)*(2*x+y))
      unfold q P
      linear_combination l
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*(q x y)^2)
    linear_combination 27*a+g
  refine ⟨h,d,?_⟩
  have b := abs_add_le (t*(t^2+2*q x y)) (-(R t x y))
  rw [show t*(t^2+2*q x y)+ -R t x y=P x y by linear_combination -e,
      abs_mul, abs_of_nonneg (by positivity : 0≤t^2+2*q x y), abs_neg] at b
  rw [←sq_abs t] at b
  have z : 3*|t|^2≤q x y := by linarith [sq_nonneg |t|]
  linear_combination 3*b+3*w+2*|t| * z

theorem bounds (w : |R t x y| ≤ |t|^3) (p : 0<q x y)
    (s : 3*x^2 ≤ q x y) :
    2*|t|≤|x| ∧ |x| ≤ 4*|t| := by
  have h := span w p
  have e : P x y=x*(q x y-x^2) := by unfold P q; ring
  have j := h.2.1
  have k := h.2.2
  rw [e,abs_mul,abs_of_nonneg (by nlinarith : 0≤q x y-x^2)] at j k
  constructor
  · apply le_of_mul_le_mul_right _ p
    have r := sq_nonneg x
    linear_combination j+|x| * r
  · apply le_of_mul_le_mul_right _ (by positivity : 0<2*q x y)
    linear_combination k+|x| * s

theorem angular_min (x y : ℤ) :
    3*x^2 ≤ q x y ∨ 3*y^2 ≤ q x y ∨ 3*(x+y)^2 ≤ q x y := by
  by_contra! h
  have n : 0 < (3*x^2-q x y)*(3*y^2-q x y)*(3*(x+y)^2-q x y) := by
    exact mul_pos (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2.1)) (sub_pos.mpr h.2.2)
  have z := sq_nonneg ((x-y)*(x+2*y)*(2*x+y))
  unfold q at n
  linarith only [n,z]

#print axioms bounds
end ThreeCubesResearch.IDTraceNorm
