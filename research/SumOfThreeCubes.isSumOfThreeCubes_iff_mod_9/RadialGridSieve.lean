import Mathlib.Tactic

/-! Divisor constraints and the quadratic cover for shrinking the denominator
on the rational-flex radial plane of a grid point. -/
namespace ThreeCubesResearch.RadialGridSieve

theorem scale_dvd {x y z h D n : ℤ} (pair : h∣x+y) (coord : h∣z)
    (cop : IsCoprime h D) (rep : x^3+y^3+z^3=n*D^3) : h∣n := by
  have dv : h∣n*D^3 := by
    rw [←rep,show x^3+y^3=(x+y)*(x^2-x*y+y^2) by ring]
    exact dvd_add (dvd_mul_of_dvd_left pair _) (dvd_pow coord (by decide : 3≠0))
  exact cop.pow_right.dvd_of_dvd_mul_right dv

theorem output_divisor {x y z t e n : ℤ} (pair : t∣x+y) (coord : t∣z)
    (rep : x^3+y^3+z^3=n*e^3) : t∣n*e^3 := by
  rw [←rep,show x^3+y^3=(x+y)*(x^2-x*y+y^2) by ring]
  exact dvd_add (dvd_mul_of_dvd_left pair _) (dvd_pow coord (by decide : 3≠0))

theorem cover {K : Type*} [CommRing K] {x y z S Z e n r : K} (pair : x+y=r*S)
    (coord : z=r*Z) (rep : x^3+y^3+z^3=n*e^3) :
    (3*r*S*(x-y))^2=3*r*S*(4*n*e^3-r^3*(S^3+4*Z^3)) := by
  rw [coord] at rep
  calc
    _ = 3*r*S*(4*(x^3+y^3)-(x+y)^3) := by simp only [mul_assoc (3:K) r S,←pair];ring
    _ = _ := by rw [pair];linear_combination 12*r*S*rep

/-- Along a homogeneous parameter line, ninth powers turn the square condition
into a conic. The value of t is forced by a single square in the base field. -/
theorem conic_injection {K : Type*} [Field K] {c A B k w : K} (unit : k≠0)
    (eq : w^2=c*k^3*(A-B*k^9)) :
    (w/k^6)^2+c*B=c*A/k^9 := by
  field_simp
  linear_combination eq

theorem separates {K : Type*} [Field K] {c A B k l w z : K} (ca : c*A≠0)
    (hk : k≠0) (hl : l≠0) (wk : w^2=c*k^3*(A-B*k^9))
    (zl : z^2=c*l^3*(A-B*l^9)) (same : (w/k^6)^2=(z/l^6)^2) : k^9=l^9 := by
  have eq : c*A/k^9=c*A/l^9 := by rw [←conic_injection hk wk,←conic_injection hl zl,same]
  exact mul_left_cancel₀ ca ((div_eq_div_iff (pow_ne_zero _ hk) (pow_ne_zero _ hl)).mp eq).symm

#print axioms scale_dvd
#print axioms cover
#print axioms separates
end ThreeCubesResearch.RadialGridSieve
