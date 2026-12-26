import Mathlib.Tactic

/-! Coefficient elimination for the quartic case of constant cubed sum.
The normalization and sign of the leading coefficient are explained in
Dec26Global63Mahler.md. -/

namespace ThreeCubesResearch.Global63

open Polynomial

private theorem horner (c : ℚ) (p : ℚ[X]) (h : C c + X*p = 0) : c = 0 ∧ p = 0 := by
  have hc : c = 0 := by simpa using congrArg (eval (0:ℚ)) h
  exact ⟨hc, by simpa [hc] using h⟩

private theorem eight_coeffs {a b c d e f g h : ℚ}
    (H : ∀ t : ℚ, a*t+b*t^2+c*t^3+d*t^4+e*t^5+f*t^6+g*t^7+h*t^8 = 0) :
    h=0 ∧ g=0 ∧ f=0 ∧ e=0 ∧ d=0 ∧ c=0 ∧ b=0 ∧ a=0 := by
  have P : C a + X*(C b + X*(C c + X*(C d + X*(C e + X*(C f + X*(C g + X*C h))))))
      = (0 : ℚ[X]) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    apply Polynomial.funext
    intro t
    simp only [eval_mul,eval_add,eval_X,eval_C,eval_zero,mul_zero]
    linear_combination H t
  obtain ⟨ha,P⟩ := horner _ _ P
  obtain ⟨hb,P⟩ := horner _ _ P
  obtain ⟨hc,P⟩ := horner _ _ P
  obtain ⟨hd,P⟩ := horner _ _ P
  obtain ⟨he,P⟩ := horner _ _ P
  obtain ⟨hf,P⟩ := horner _ _ P
  obtain ⟨hg,P⟩ := horner _ _ P
  exact ⟨by simpa using P,hg,hf,he,hd,hc,hb,ha⟩

set_option maxHeartbeats 1600000 in
/-- After fixing the linear pair sum, the only normalized quartic is Mahler's. -/
theorem quartic_elimination {b h r u v w p : ℚ} (hr : r ≠ 0)
    (H : ∀ t : ℚ, 27*t^3 + t*(u + v*t + w*t^2 + p*t^3 + 2*t^4)^2 +
      4*(r + (2*h-b^2)*t + 2*b*t^2 - t^3)^3 = 4*r^3) :
    r^2 = 9 ∧ b=0 ∧ h=0 ∧ u=0 ∧ v = -3*r ∧ w=0 ∧ p=0 := by
  have K (t : ℚ) :
    (-12*b^2*r^2 + 24*h*r^2 + u^2)*t +
    (12*b^4*r - 48*b^2*h*r + 24*b*r^2 + 48*h^2*r + 2*u*v)*t^2 +
    (-4*b^6 + 24*b^4*h - 48*b^3*r - 48*b^2*h^2 + 96*b*h*r + 32*h^3 -
      12*r^2 + 2*u*w + v^2 + 27)*t^3 +
    (24*b^5 - 96*b^3*h + 72*b^2*r + 96*b*h^2 - 48*h*r + 2*p*u + 2*v*w)*t^4 +
    (-60*b^4 + 144*b^2*h - 48*b*r - 48*h^2 + 2*p*v + 4*u + w^2)*t^5 +
    (80*b^3 - 96*b*h + 2*p*w + 12*r + 4*v)*t^6 +
    (-60*b^2 + 24*h + p^2 + 4*w)*t^7 + (24*b + 4*p)*t^8 = 0 := by
    linear_combination H t
  obtain ⟨k8,k7,k6,k5,k4,k3,k2,_⟩ := eight_coeffs K
  have ep : p = -6*b := by linear_combination k8/4
  subst p
  have ew : w = 6*(b^2-h) := by linear_combination k7/4
  subst w
  have ev : v = 6*h*b-2*b^3-3*r := by linear_combination k6/4
  subst v
  have eu : u = 3*h^2+3*b*r := by linear_combination k5/4
  subst u
  have eq : h*(b*h+r) = 0 := by linear_combination -k4/12
  have eq3 : 24*b^2*h^2 + 24*b*h*r - 4*h^3 + 27 - 3*r^2 = 0 := by
    linear_combination k3
  have eh : h = 0 := by
    rcases mul_eq_zero.mp eq with eh|eb
    · exact eh
    have er : r = -b*h := by linear_combination eb
    subst r
    have hb : b ≠ 0 := by intro e; simp [e] at hr
    have ht : h ≠ 0 := by intro e; simp [e] at hr
    have eq2 : b*h^2*(b^2+h) = 0 := by linear_combination k2/6
    have hh : h = -b^2 := by
      have hz := (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hb (pow_ne_zero _ ht))
      linear_combination hz
    subst h
    have hf : 27 + b^6 = 0 := by linear_combination eq3
    linarith [show 0 ≤ b^6 by positivity]
  subst h
  have eb : b = 0 := by
    apply (mul_eq_zero.mp (show b*r^2 = 0 by linear_combination k2/6)).resolve_right
    exact pow_ne_zero _ hr
  subst b
  exact ⟨by linear_combination -eq3/3,rfl,rfl,by ring,by ring,by ring,by ring⟩

theorem quartic_recovery {b h r u v w p : ℚ} (hr : r ≠ 0)
    (H : ∀ t : ℚ, 27*t^3 + t*(u + v*t + w*t^2 + p*t^3 + 2*t^4)^2 +
      4*(r + (2*h-b^2)*t + 2*b*t^2 - t^3)^3 = 4*r^3)
    (t : ℚ) :
    u + v*(r*t) + w*(r*t)^2 + p*(r*t)^3 + 2*(r*t)^4 = r^2*(18*t^4-3*t) ∧
    r + (2*h-b^2)*(r*t) + 2*b*(r*t)^2 - (r*t)^3 = r*(1-9*t^3) := by
  obtain ⟨er,eb,eh,eu,ev,ew,ep⟩ := quartic_elimination hr H
  rw [eu,ev,ew,ep,eh,eb]
  rcases mul_eq_zero.mp (show (r-3)*(r+3) = 0 by linear_combination er) with e|e
  · rw [show r = 3 by linarith]
    constructor <;> ring
  · rw [show r = -3 by linarith]
    constructor <;> ring

end ThreeCubesResearch.Global63
