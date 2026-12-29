import Mathlib

/-! Low-order Padé rows and sharp examples for the integral binary cubic. -/
namespace ThreeCubesResearch.ICN.Thue
section Low
variable {R : Type*} [CommRing R]

def residual (u p q : R) : R := p^3-p*q^2+u*q^3

theorem reflection (u p q : R) :
    residual u (-p) q = -residual (-u) p q := by unfold residual; ring

theorem zero_rows (u : R) :
    residual u u 1 = u^3 ∧
    residual u (-u) (u^2-1) = u^5*(u^2-2) ∧
    residual u (2*u^3-u) (3*u^2-1) = u^7*(8*u^2-3) ∧
    residual u (-7*u^3+2*u) (3*u^4-9*u^2+2) = u^9*(27*u^4-180*u^2+44) := by
  unfold residual
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem one_rows (u : R) :
    residual u (5*u-4) (3*u-4) = u^3*(27*u-28) ∧
    residual u (131*u^2-284*u+112) (59*u^2-228*u+112) =
      u^5*(205379*u^2-588924*u+262640) ∧
    residual u (20983*u^3-86232*u^2+82096*u-21440)
      (7737*u^3-58584*u^2+71376*u-21440) =
      u^7*(463145864553*u^3-2538259881128*u^2+2763419282640*u-782141812800) := by
  unfold residual
  exact ⟨by ring,by ring,by ring⟩

theorem one_four (u : R) :
    residual u (7171923*u^4-47527480*u^3+79542864*u^2-47624896*u+9292544)
      (2267715*u^4-28229064*u^3+61538256*u^2-42978624*u+9292544) =
    u^9*(11661795415111750875*u^4-103489905533845308408*u^3+
      199378653866343619920*u^2-130187458435276603584*u+26965319657172796160) := by
  unfold residual
  ring

end Low

def H (m d c : ℤ) := d^3-m^2*d*c^2+4*c^3
def d (t : ℤ) := t*(27*t^3-5)
def c (t : ℤ) := 9*t^3-1
def x (t : ℤ) := 81*t^7-15*t^4-t
def y (t : ℤ) := -81*t^7+42*t^4-4*t
def z (t : ℤ) := -81*t^6+24*t^3-1
def n (t : ℤ) := 7*t^3-1

theorem exact_min_example (m : ℤ) : H m 1 1=5-m^2 := by unfold H; ring

theorem sharp_family (t : ℤ) :
    H (3*t) (d t) (c t)=4*n t ∧
    x t + y t = d t ∧ x t-y t=6*d t*t^3-3*c t*t ∧ z t=c t-3*d t*t^2 ∧
    (x t)^3+(y t)^3+(z t)^3=n t := by
  unfold H x y z d c n
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem sharp_hard (k : ℤ) : 9 ∣ n (3*k+1)-6 := by
  exact ⟨21*k^3+21*k^2+7*k,by unfold n; ring⟩

theorem sharp_lower {t : ℤ} (ht : 0<t) :
    0<n t ∧ (n t)^4 < (d t)^3 ∧ (n t)^7 < 4*(x t)^3 := by
  have t1 : 1 ≤ t := by omega
  have t3 : 1 ≤ t^3 := one_le_pow₀ t1
  have n0 : 0<n t := by unfold n; omega
  have n1 : n t ≤ 7*t^3 := by unfold n; omega
  have d1 : 22*t^4 ≤ d t := by unfold d; nlinarith [mul_le_mul_of_nonneg_left t3 ht.le]
  have t4 : t ≤ t^4 := by nlinarith [mul_le_mul_of_nonneg_left t3 ht.le]
  have t7 : t^4 ≤ t^7 := by nlinarith [mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ t^4)]
  have x1 : 65*t^7 ≤ x t := by unfold x; omega
  refine ⟨n0,?_,?_⟩
  · calc
      (n t)^4 ≤ (7*t^3)^4 := pow_le_pow_left₀ n0.le n1 _
      _ < (22*t^4)^3 := by
        ring_nf
        nlinarith [show 0 < t^12 by positivity]
      _ ≤ (d t)^3 := pow_le_pow_left₀ (by positivity) d1 _
  · calc
      (n t)^7 ≤ (7*t^3)^7 := pow_le_pow_left₀ n0.le n1 _
      _ < 4*(65*t^7)^3 := by
        ring_nf
        nlinarith [show 0 < t^21 by positivity]
      _ ≤ 4*(x t)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) x1 _) (by decide)

#print axioms reflection
#print axioms zero_rows
#print axioms one_rows
#print axioms one_four
#print axioms exact_min_example
#print axioms sharp_family
#print axioms sharp_hard
#print axioms sharp_lower
end ThreeCubesResearch.ICN.Thue
