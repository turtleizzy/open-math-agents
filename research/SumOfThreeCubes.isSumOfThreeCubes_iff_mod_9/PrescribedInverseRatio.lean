import Mathlib

/-! Exact cancellation and the contact center when a specified coordinate
of a supplied point passes the inverse-ratio quartic test. -/
namespace ThreeCubesResearch.PrescribedInverseRatio

/-- In the cubefree application h is the part of n supported on r, with
n=h*k, r³=h*s and r∣s. Hence each divisor of the two indicated terms
also divides the coordinate scaling numerator. -/
theorem content_divides {r h k s e δ : ℤ} (rs : r ∣ s)
    (cop : IsCoprime r (k*e^3))
    (df : δ ∣ h*(k*e^3-2*s)) (dj : δ ∣ r*h*(2*k*e^3-s)) :
    δ ∣ h*(k*e^3+s) := by
  obtain ⟨u,hu⟩ := rs
  obtain ⟨a,b,hb⟩ := cop
  have both : (a+2*b*u)*r+b*(k*e^3-2*s)=1 := by rw [hu]; linear_combination hb
  obtain ⟨F,hF⟩ := df
  obtain ⟨J,hJ⟩ := dj
  refine ⟨(a+2*b*u)*J+(b*(2*k*e^3-s)-1)*F,?_⟩
  linear_combination (a+2*b*u)*hJ+(b*(2*k*e^3-s)-1)*hF -
    h*(2*k*e^3-s)*both

theorem sum_identity {R : Type*} [CommRing R] (N r : R) :
    N*(N-2*r^3)^3+(r*(2*N-r^3))^3=(N+r^3)^3*(N-r^3) := by ring

/-- Signed notation allows f/δ to be negative. The constructed center
has the integral representative (a,b,r*B,e*B). -/
theorem center_on {a b c n e r δ f B : ℤ} (hd : δ ≠ 0)
    (hf : δ*f=n*e^3-2*r^3) (hB : δ*B=n*e^3+r^3)
    (hc : δ*c= -r*(2*n*e^3-r^3))
    (on : a^3+b^3+c^3=n*(e*f)^3) :
    a^3+b^3+(r*B)^3=n*(e*B)^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hd : δ^3 ≠ 0)
  calc
    _ = δ^3*(n*(e*f)^3-c^3+(r*B)^3) := by linear_combination δ^3*on
    _ = (n*e^3)*(δ*f)^3-(δ*c)^3+(r*(δ*B))^3 := by ring
    _ = _ := by rw [hf,hc,hB]; ring_nf; linear_combination -(n*e^3)*(δ^2*B^2+δ*B*(n*e^3+r^3)+(n*e^3+r^3)^2)*hB

theorem center_tangent {a b c n e r δ f B : ℤ} (hd : δ ≠ 0)
    (hf : δ*f=n*e^3-2*r^3) (hB : δ*B=n*e^3+r^3)
    (hc : δ*c= -r*(2*n*e^3-r^3)) (on : a^3+b^3+c^3=n*(e*f)^3) :
    a^3+b^3+(r*B)^2*c=n*(e*B)^2*(e*f) := by
  have q := center_on hd hf hB hc on
  have polar : B*(n*e^3-r^3)+r^2*c=n*e^3*f := by
    apply mul_left_cancel₀ hd
    linear_combination (n*e^3-r^3)*hB + r^2*hc - (n*e^3)*hf
  linear_combination q + B^2*polar

/-- The bounded content can take values only among the divisors of 3n². -/
theorem bounded_factors {r n e δ : ℤ} (cop : IsCoprime δ e)
    (hf : δ ∣ n*e^3-2*r^3) (hj : δ ∣ r*(2*n*e^3-r^3)) : δ ∣ 3*n^2 := by
  have raw : δ ∣ (3*n^2)*e^6 := by
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hj
    exact ⟨(3*n*e^3-2*r^3)*x+4*r^2*y,
      by linear_combination (3*n*e^3-2*r^3)*hx+4*r^2*hy⟩
  exact (cop.pow_right (n:=6)).dvd_of_dvd_mul_right raw

theorem half_relation {n e r δ f B : ℤ} (hf : δ*f=n*e^3-2*r^3)
    (hB : δ*B=n*e^3+r^3) : 2*(δ*B)=3*n*e^3-δ*f := by linear_combination hf+2*hB

theorem real_decrease {n t : ℝ} (side : 0 < t^3*(t^3-2*n)) :
    |n+t^3| < |n-2*t^3| := by
  have g : (n+t^3)^2 < (n-2*t^3)^2 := by nlinarith
  nlinarith [sq_abs (n+t^3),sq_abs (n-2*t^3),abs_nonneg (n+t^3),abs_nonneg (n-2*t^3)]

theorem branch_identity {R : Type*} [CommRing R] (n t : R) :
    (t^4-2*n*t)^3-n*(n-2*t^3)^3=(t^3-n)*(n+t^3)^3 := by ring

theorem derivative_numerator {R : Type*} [CommRing R] (n t : R) :
    (4*t^3-2*n)*(n-2*t^3)+6*t^2*(t^4-2*n*t) = -2*(n+t^3)^2 := by ring

theorem resolvent_coefficients {R : Type*} [CommRing R] (n z : R) :
    (2*z)*(-2*n)-4*(-n*z)=0 ∧
    -(2*z)^2*(-n*z)-(-2*n)^2 = -4*n*(n-z^3) := by constructor <;> ring

#print axioms branch_identity
#print axioms derivative_numerator
#print axioms resolvent_coefficients
#print axioms content_divides
#print axioms center_on
#print axioms center_tangent
#print axioms bounded_factors
#print axioms half_relation
#print axioms real_decrease
end ThreeCubesResearch.PrescribedInverseRatio
