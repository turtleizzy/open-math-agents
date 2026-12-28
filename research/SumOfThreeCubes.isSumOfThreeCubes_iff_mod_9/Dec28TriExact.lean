import Dec28TriWeight
import Dec28TriHeight

/-! Strong divisibility at two converts the three tests into exact equality. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress

variable {x y z n a b c : ℤ} {k : ℕ}

theorem Weighted.exact (h : Weighted n x y z a b c) (pr : Primitive x y z)
    (pos : 0<a*b*c) (r : Range n x y z) (d : 2^k∣R n x y z)
    (size : 86*(a*b*c)*x^2≤2^k*y^2) : n=x^3+y^3+z^3 := by
  by_contra hn
  have ne : R n x y z≠0 := sub_ne_zero.mpr (Ne.symm hn)
  have er := r.upper
  have px : 0<x^6 := by nlinarith [sq_pos_of_ne_zero ne]
  have pc : 0<a*b*c*x^6 := mul_pos pos px
  have q := Int.le_of_dvd (mul_pos pos (sq_pos_of_ne_zero ne)) (h.product pr d)
  have r₁ := mul_le_mul_of_nonneg_right size (show 0≤27*x^4 by positivity)
  have r₂ := mul_le_mul_of_nonneg_left (W_lower x y z) (show (0:ℤ)≤2^k by positivity)
  have r₃ := mul_le_mul_of_nonneg_left er pos.le
  linarith only [r₁,r₂,r₃,q,pc]

theorem Tests.exact (h : Tests n x y z) (pr : Primitive x y z)
    (r : Range n x y z) (d : 2^k∣R n x y z) (size : 86*x^2≤2^k*y^2) :
    n=x^3+y^3+z^3 :=
  h.unit.exact pr (by decide) r d (by simpa using size)

theorem Tests.balanced (h : Tests n x y z) (pr : Primitive x y z)
    (r : Range n x y z) (d : 512∣R n x y z) (size : |x|≤2*|y|) :
    n=x^3+y^3+z^3 := by
  apply h.exact (k:=9) pr r d
  have e := pow_le_pow_left₀ (abs_nonneg _) size 2
  rw [sq_abs,mul_pow,sq_abs] at e
  nlinarith [sq_nonneg y]

#print axioms Weighted.exact
#print axioms Tests.balanced

end ThreeCubesResearch.ThreeNorms
