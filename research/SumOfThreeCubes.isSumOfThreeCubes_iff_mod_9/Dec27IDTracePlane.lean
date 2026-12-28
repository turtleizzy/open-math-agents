import Mathlib

/-! The untwisted Hesse trace plane at the ramified prime. -/
namespace ThreeCubesResearch.IDTracePlane

def H (x y z a b e : ℤ) :=
    (e^3+2*a^3+2*b^3-3*a*b*(a+b))*x+(e^3-a^3-b^3-3*a^2*b+6*a*b^2)*y+
      3*e*(a^2-a*b+b^2)*z

private theorem lift {a : ℤ} (h : (a : ZMod 3) = 0) : 3 ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h

private theorem cube (a : ZMod 3) : a^3=a := by decide +revert

theorem obstruction {x y z a b e : ℤ}
    (hx : (x : ZMod 3) ≠ 0) (hy : (y : ZMod 3) = x) (hz : (z : ZMod 3) = x)
    (hh : H x y z a b e = 0) : 3 ∣ e ∧ 3 ∣ a ∧ 3 ∣ b := by
  have h : 3 ∣ a+b-e := by
    apply lift
    have H₀ := congrArg (fun k : ℤ => (k : ZMod 3)) hh
    unfold H at H₀
    push_cast at H₀ ⊢
    rw [hy,hz,cube,cube,cube] at H₀
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h6 : (6 : ZMod 3) = 0 := by decide
    rw [h3,h6] at H₀
    apply mul_left_cancel₀ hx
    linear_combination H₀ - (e : ZMod 3) * (x : ZMod 3) * h3
  obtain ⟨t,ht⟩ := h
  have ha : a=e+3*t-b := by omega
  let K := (2*x-y)*t*(e^2+3*e*t+3*t^2)+e*t*(2*e+3*t)*z-
      a*b*((e+3*t)*x-b*y+e*z)
  have hk : e^3*(x+z)+3*K=0 := by
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    unfold K
    unfold H at hh
    rw [ha] at hh ⊢
    linear_combination hh
  have hd : 3 ∣ e := by
    apply lift
    have H₁ := congrArg (fun k : ℤ => (k : ZMod 3)) hk
    push_cast at H₁
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [cube,hz,h3] at H₁
    apply mul_left_cancel₀ hx
    linear_combination -H₁ + (e : ZMod 3) * (x : ZMod 3) * h3
  obtain ⟨u,hu⟩ := hd
  have hk' : 9*u^3*(x+z)+K = 0 := by
    rw [hu] at hk
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
    linear_combination hk
  have hd : 3 ∣ b := by
    apply lift
    unfold K at hk'
    rw [ha,hu] at hk'
    have H₂ := congrArg (fun k : ℤ => (k : ZMod 3)) hk'
    push_cast at H₂
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h9 : (9 : ZMod 3) = 0 := by decide
    rw [h3,h9,hy,hz] at H₂
    apply mul_left_cancel₀ hx
    linear_combination -H₂ - (x : ZMod 3) * cube (b : ZMod 3)
  omega

#print axioms obstruction
end ThreeCubesResearch.IDTracePlane
