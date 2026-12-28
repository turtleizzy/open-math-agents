import Mathlib

/-! Distinct square classes for nearby values of C X² - B.
In the cubic family use C = 27, B = 4 b⁶ and X = a³. -/
namespace ThreeCubesResearch.ID.Same

variable {C B d x y z r s t : ℤ}

theorem determinant (h : C*x^2-d*r^2=B) (k : C*y^2-d*s^2=B) :
    d*(x*s-y*r)*(x*s+y*r)=B*(y^2-x^2) := by
  linear_combination y^2*h-x^2*k

theorem det_pos (h : C*x^2-d*r^2=B) (k : C*y^2-d*s^2=B)
    (hB : 0<B) (hd : 0<d) (hx : 0<x) (hxy : x<y) (hr : 0<r) (hs : 0<s) :
    0<x*s-y*r := by
  have hy := hx.trans hxy
  have hp : 0<d*(x*s-y*r)*(x*s+y*r) := by
    rw [determinant h k]
    exact mul_pos hB (by nlinarith)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hp (by positivity)) (by positivity)

theorem det_increasing (h : C*x^2-d*r^2=B) (k : C*y^2-d*s^2=B)
    (l : C*z^2-d*t^2=B) (hB : 0<B) (hd : 0<d)
    (hx : 0<x) (hxy : x<y) (hyz : y<z) (hr : 0<r) (hs : 0<s) (ht : 0<t) :
    x*s-y*r < x*t-z*r := by
  have hy := hx.trans hxy
  have hi := det_pos h k hB hd hx hxy hr hs
  have hj := det_pos k l hB hd hy hyz hs ht
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [mul_pos hx hj,mul_pos (sub_pos.mpr hyz) hi]

theorem spacing (h : C*x^2-d*r^2=B) (k : C*y^2-d*s^2=B)
    (hB : 0<B) (hd : 0<d) (hx : 0<x) (hxy : x<y) (hr : 0<r) (hs : 0<s)
    (hc : y^2≤d*s^2) (ht : y≤8*x) :
    d≤64*B^2 ∧ x*s-y*r≤8*B := by
  have hy := hx.trans hxy
  have hi := det_pos h k hB hd hx hxy hr hs
  let q := x*s-y*r
  have hq : 0<q := hi
  have hs1 : d*q*(x*s)≤B*y^2 := by
    have hh : d*q*(x*s+y*r)=B*(y^2-x^2) := determinant h k
    linarith only [hh,show 0≤B*x^2 by positivity,show 0≤d*q*y*r by positivity]
  have hs2 : d*q*s≤8*B*y := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [hs1,mul_le_mul_of_nonneg_right ht (show 0≤d*q*s by positivity)]
  have hs3 := pow_le_pow_left₀ (show 0≤d*q*s by positivity) hs2 2
  have hs4 := mul_le_mul_of_nonneg_left hc (show 0≤d*q^2 by positivity)
  have hs5 : d*q^2≤64*B^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    linarith only [hs3,hs4]
  have hq1 : 1≤q^2 := by nlinarith
  have hd1 : 1≤d := by omega
  change d≤64*B^2 ∧ q≤8*B
  constructor
  · linarith only [hs5,mul_le_mul_of_nonneg_left hq1 hd.le]
  nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg q)]

#print axioms determinant
#print axioms det_pos
#print axioms det_increasing
#print axioms spacing

end ThreeCubesResearch.ID.Same
