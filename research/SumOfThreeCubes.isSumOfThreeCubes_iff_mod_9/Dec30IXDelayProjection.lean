import Dec30IXHingeSupport

/-! Projection and coefficient tests for changes preceding a degree drop. -/
namespace ThreeCubesResearch.IX.Delay

open Polynomial

variable {K : Type*} [Field K]

/-- The coefficient u of the zero-price residual survives against the
preceding law's first component at order E. -/
theorem survives {F D L : K[X]} {u : ℕ} {c : K}
    (hF : F.coeff u ≠ 0) (hD : X^(u+1) ∣ D) (hc : c ≠ 0) :
    (C c * F - L*D).coeff u ≠ 0 := by
  have hm : X^(u+1) ∣ L*D := dvd_mul_of_dvd_right hD _
  rw [coeff_sub, coeff_C_mul, X_pow_dvd_iff.mp hm u (by omega), sub_zero]
  exact mul_ne_zero hc hF

/-- At an active terminal denominator of positive order, projection through
the positive-price run subtracts only a linear multiple of this denominator. -/
theorem difference {F D G H J : K[X]} {z : K} {d m : ℕ}
    (h₁ : F-G*D = C z * X^d)
    (h₂ : F * X^m - D * H = J) :
    D * (H - G * X^m) = C z * X^(d+m) - J := by
  rw [pow_add]
  linear_combination X^m*h₁ - h₂

/-- Projection of the outside laws at the two ends of the positive
run leaves an affine direction. No cancellation occurs at the origin. -/
theorem initial {F D : K[X]} {r c : K} (hD : D.coeff 0 = 0)
    (hF : F.coeff 0 ≠ 0) (hc : c ≠ 0) :
    (C c * F - C r * D).coeff 0 ≠ 0 := by
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, hD, mul_zero, sub_zero]
  exact mul_ne_zero hc hF

/-- Either one or two active indices in the projected denominator are
allowed. This comparison uses the first positive coefficient of a shifted
power and works for any degrees. -/
theorem cap [CharZero K] {G F : K[X]} {q e a k t : ℕ} {α c r : K}
    (hc : c ≠ 0) (hr : r ≠ 0) (he : 0 < e)
    (hG : X^q ∣ G) (hF : X^(a-k) ∣ F)
    (h : G * F = X^(q+t) * (C α + C c * (X + C r)^e)) :
    a ≤ k+t+1 := by
  by_contra h'
  have hd := mul_dvd_mul hG hF
  rw [h, ← pow_add] at hd
  have hh := (pow_dvd_pow X (by omega : q+t+2 ≤ q+(a-k))).trans hd
  rw [pow_add _ (q+t) 2] at hh
  have h₂ := (mul_dvd_mul_iff_left (pow_ne_zero (q+t) (X_ne_zero (R:=K)))).mp hh
  have h₁ := X_pow_dvd_iff.mp h₂ 1 (by decide)
  apply ThreeCubesResearch.IX.Hinge.first hc hr he
  simpa using h₁

/-- A high covered length at the positive run requires large incoming
multiplicity in the overlap estimate. -/
theorem overlap {d g f E x y : ℝ} (hE : 0 < E) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hx : (d/2+1/4)*E ≤ g*x)
    (hy : (d/2-1/4)*E ≤ f*y) (hxy : 4*(x+y) ≤ 7*E) :
    (2*d+1)*f + (2*d-1)*g ≤ 7*g*f := by
  apply le_of_mul_le_mul_right _ hE
  linarith [mul_le_mul_of_nonneg_left hx hf,
    mul_le_mul_of_nonneg_left hy hg, mul_le_mul_of_nonneg_left hxy (mul_nonneg hg hf)]

/-- Order of the first projection at a vanishing denominator.
If the two products tie, the incoming cap is strictly earlier, and
if the first wins then the residual was already a pure power. -/
theorem terminal {m g E x z W : ℝ} (hE : 0 < E) (hpos : 0 < m) (hg : m+1 ≤ g)
    (hz : 0 < z) (hz' : z+W ≤ E)
    (hx : g*x=(m-3/4)*E+z+W) : W < E ∧ x < E := by
  have hm : 0 < g := by linarith
  constructor
  · linarith
  · apply lt_of_mul_lt_mul_left _ hm.le
    linarith [mul_le_mul_of_nonneg_right hg hE.le]

/-- At a nonconstant drop, both multiplicities are strictly below
degree minus one on the positive run. -/
theorem strict {d b g e f a u z w : ℤ} (h₁ : 2*w ≥ z) (h₂ : 3*w-z+1 ≤ g)
    (h₃ : 3*g=z+d-1)
    (h₄ : 2*u ≥ a) (h₅ : 3*u-a+1 ≤ e) (h₆ : 3*f=d+a-1)
    (h₇ : 3*e=a+b-1) (h₈ : b < d) :
    g ≤ d-3 ∧ f ≤ d-5 := by omega

#print axioms survives
#print axioms difference
#print axioms initial
#print axioms cap
#print axioms overlap
#print axioms terminal
#print axioms strict

end ThreeCubesResearch.IX.Delay
