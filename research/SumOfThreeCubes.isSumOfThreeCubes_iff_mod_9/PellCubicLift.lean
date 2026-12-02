import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Elementary necessary conditions for a pure cubic cover of the pair-sum pencil at 114. -/
namespace ThreeCubesResearch.PellCubicLift

theorem square_identity {n c d t a w : ℚ} (hc : c*d = n-t^3)
    (h : d^3+3*d*w^2+4*(t+a*d)^3=4*n) (hd : d≠0) :
    3*c^2*w^2= -(1+4*a^3)*(n-t^3)^2-12*a^2*c*t*(n-t^3)-12*a*c^2*t^2+4*c^3 := by
  rw [←hc]
  apply mul_left_cancel₀ hd
  linear_combination c^2*h-4*c^2*hc

theorem three_division {n d z : ℚ} (hd : d≠0)
    (ht : (-12*d*z)^3 = -4*(432*d^3*(4*n-d^3))) :
    d^3+z^3=4*n := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  linear_combination -ht/1728

private theorem three_mult (a : ℤ) : (3*(a:ZMod 9)=0) ↔ 3∣a := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (3*a) 9
  push_cast at h
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem nine_table : ∀ a b c : ZMod 9,
    a^3+b^3 = 114*c^3 → ¬(3*a=0 ∧ 3*b=0 ∧ 3*c=0) →
    c^2=0 ∧ a^2-a*b+b^2=3 := by decide

theorem integral_parameter {a b c d t : ℤ} (hc : c≠0)
    (prim : ¬(3∣a ∧ 3∣b ∧ 3∣c)) (cube : a^3+b^3=114*c^3)
    (pair : 114*c*d=(114-t^3)*(a+b)) : 3∣d := by
  have eq0 : (114*c)*(d*(a^2-a*b+b^2)-(114-t^3)*c^2)=0 := by
    linear_combination (a^2-a*b+b^2)*pair+(114-t^3)*cube
  have cne : (114:ℤ)*c≠0 := mul_ne_zero (by decide) hc
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp eq0).resolve_left cne)
  have mod9 := congrArg (fun v:ℤ => (v:ZMod 9)) cube
  have eq9 := congrArg (fun v:ℤ => (v:ZMod 9)) eq
  push_cast at mod9 eq9
  obtain ⟨cz,k⟩ := nine_table a b c mod9 (by simpa only [three_mult] using prim)
  rw [cz,k,mul_zero,mul_comm] at eq9
  exact (three_mult d).mp eq9

theorem pole_divisor (A : Polynomial ℤ) (t : ℤ) (h : t ∣ A.eval t) :
    t ∣ A.eval 0 := by
  have h₀ : t ∣ A.eval t-A.eval 0 := by simpa using Polynomial.sub_dvd_eval_sub t 0 A
  simpa using dvd_sub h h₀

#print axioms pole_divisor
#print axioms square_identity
#print axioms three_division
#print axioms integral_parameter
end ThreeCubesResearch.PellCubicLift
