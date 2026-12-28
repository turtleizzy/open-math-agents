import Dec28SACoeffs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The exact quotient expansion of the norm ratio and its first two cancellations. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

variable {K : Type*} [Field K]

/-- These are the factors inverted in the skew-return identities. -/
structure Good (x : K) : Prop where
  ha : a x ≠ 0
  hb : b x ≠ 0
  hu : u x ≠ 0
  hv : v x ≠ 0
  hh : h x ≠ 0
  hF : F x ≠ 0

def p (x : K) := a x*v x/3
def q (x : K) := -F x/L x
def c (x : K) := 16*b x ^ 2*h x/(243*a x*u x ^ 4*v x ^ 2)
def f (x : K) := -8*b x ^ 2*phi x/(2187*a x ^ 3*u x ^ 6*v x ^ 3)
def gamma (x : K) := omega x/(a x ^ 2*alpha x ^ 2)
def g₀ (x : K) := 27*a x ^ 6*alpha x ^ 4/delta x ^ 3
def H₀ (x : K) := -81*a x ^ 2*u x*alpha x ^ 3

/-- Here `T = k^10 t`, so `r/k^2 = alpha x * T`. -/
def quotient (x T : K) := p x*T + q x/T + c x/T^3 + f x/T^5
def g (x T : K) := evalG x ((alpha x*T)^2)/(alpha x ^ 2*delta x ^ 3)
def H (x T : K) := 3*(alpha x*T)*evalI x ((alpha x*T)^2)/alpha x ^ 2
def lam (x T : K) :=
  -evalE x ((alpha x*T)^2)/(3*(alpha x*T)*evalI x ((alpha x*T)^2))

variable {x : K}

theorem Good.alpha_ne (hx : Good x) : alpha x ≠ 0 := mul_ne_zero hx.hu hx.hv

variable [CharZero K]

theorem Good.delta_ne (hx : Good x) : delta x ≠ 0 :=
  mul_ne_zero (by norm_num) hx.hb

theorem Good.p_ne (hx : Good x) : p x ≠ 0 :=
  div_ne_zero (mul_ne_zero hx.ha hx.hv) (by norm_num)

theorem Good.L_ne (hx : Good x) : L x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx.hu)) hx.hv

theorem Good.q_ne (hx : Good x) : q x ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr hx.hF) hx.L_ne

theorem Good.c_ne (hx : Good x) : c x ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx.hb)) hx.hh)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx.ha)
      (pow_ne_zero _ hx.hu)) (pow_ne_zero _ hx.hv))

theorem Good.I₂_ne (hx : Good x) : I₂ x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ha)) hx.hu

theorem coeff₃ (x : K) :
    E₃ x*alpha x + 3*I₂ x*p x = 0 := by
  unfold E₃ alpha I₂ p
  field_simp
  ring

theorem Good.coeff₂ (hx : Good x) :
    E₂ x*alpha x + 3*I₁ x*p x + 3*I₂ x*q x*alpha x ^ 2 = 0 := by
  unfold E₂ alpha I₁ p I₂ q L
  have ha := hx.ha
  field_simp [ha,hx.hu,hx.hv]
  unfold a u v F
  ring

theorem Good.coeff₁ (hx : Good x) :
    E₁ x*alpha x + 3*I₀ x*p x + 3*I₁ x*q x*alpha x ^ 2 +
      3*I₂ x*c x*alpha x ^ 4 = 0 := by
  unfold E₁ I₀ p I₁ q L I₂ c alpha
  have ha := hx.ha
  field_simp [ha,hx.hu,hx.hv]
  unfold a b u v F h
  ring

theorem Good.coeff₀ (hx : Good x) :
    E₀ x + 3*I₀ x*q x*alpha x + 3*I₁ x*c x*alpha x ^ 3 +
      3*I₂ x*f x*alpha x ^ 5 = 0 := by
  unfold E₀ I₀ q L I₁ c I₂ f alpha
  have ha := hx.ha
  field_simp [ha,hx.hu,hx.hv]
  unfold a b u v F h phi
  ring

theorem Good.f_eq (hx : Good x) :
    f x = -(E₀ x + 3*(q x*alpha x)*I₀ x + 3*(c x*alpha x ^ 3)*I₁ x) /
      (3*I₂ x*alpha x ^ 5) := by
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hx.I₂_ne)
    (pow_ne_zero _ hx.alpha_ne))]
  linear_combination hx.coeff₀

/-- Exact remainder after matching the four nonnegative powers of `T^2`. -/
def remainder (x T : K) :=
  3*alpha x*((c x*I₀ x + f x*alpha x ^ 2*I₁ x)*T^2 + f x*I₀ x)

set_option maxHeartbeats 600000 in
theorem Good.quotient_eq (hx : Good x) {T : K} (ht : T ≠ 0) :
    T^4 * (evalE x ((alpha x*T)^2) +
      3*(alpha x*T)*evalI x ((alpha x*T)^2)*quotient x T) = remainder x T := by
  unfold evalE evalI quotient remainder
  simp only [mul_add, mul_div_assoc', ← mul_assoc]
  field_simp [ht]
  linear_combination
    alpha x ^ 5*T^10 * coeff₃ x + alpha x ^ 3*T^8 * hx.coeff₂ +
    alpha x*T^6 * hx.coeff₁ + T^4 * hx.coeff₀

theorem Good.lam_eq (hx : Good x) {T : K} (ht : T ≠ 0)
    (hi : evalI x ((alpha x*T)^2) ≠ 0) :
    lam x T = quotient x T -
      remainder x T/(T^4 * (3*(alpha x*T)*evalI x ((alpha x*T)^2))) := by
  unfold lam
  have hd := mul_ne_zero (mul_ne_zero (by norm_num : (3:K) ≠ 0)
    (mul_ne_zero hx.alpha_ne ht)) hi
  rw [← hx.quotient_eq ht, mul_div_mul_left _ _ (pow_ne_zero 4 ht)]
  rw [add_div, mul_div_cancel_left₀ _ hd]
  ring

theorem Good.g_eq (hx : Good x) {T : K} (ht : T ≠ 0) :
    g x T = g₀ x*T^6*(1 + gamma x/T^2) +
      (G₀ x + G₁ x*(alpha x*T)^2)/(alpha x ^ 2*delta x ^ 3) := by
  unfold g evalG g₀ gamma G₂ G₃
  field_simp [ht,hx.ha,hx.alpha_ne,hx.delta_ne]
  ring

omit [CharZero K] in
theorem Good.H_eq (hx : Good x) (T : K) :
    H x T = H₀ x*T^5 +
      3*(alpha x*T)*(I₀ x + I₁ x*(alpha x*T)^2)/alpha x ^ 2 := by
  unfold H H₀ evalI I₂
  field_simp [hx.alpha_ne]
  ring

#print axioms coeff₃
#print axioms Good.coeff₂
#print axioms Good.coeff₁
#print axioms Good.coeff₀
#print axioms Good.f_eq
#print axioms Good.quotient_eq
#print axioms Good.lam_eq
#print axioms Good.g_eq
#print axioms Good.H_eq

end ThreeCubesResearch.CubicBalance.SkewAlgebra
