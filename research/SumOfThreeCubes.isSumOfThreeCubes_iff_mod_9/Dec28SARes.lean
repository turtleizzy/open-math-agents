import Dec28SASchur

/-! Two fixed nonzero integers control all common prime factors of the real and imaginary parts. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

section
variable {R : Type*} [Field R] {n t : R}

def exceptional₁ {F : Type*} [CommRing F] (n : F) := (8-n^2)^2-(88*n)^2
def exceptional₂ {F : Type*} [CommRing F] (n : F) := (856*n^2-64)^2+72*n^2*(48-72*n^2)^2

theorem first_case (h₂ : (2:R)≠0) (h₃ : (3:R)≠0)
    (hr : re n t=0) (hb : b t=0) : exceptional₁ n=0 := by
  have he : t^2=1 := by
    apply mul_left_cancel₀ h₃
    unfold b at hb
    linear_combination hb
  have ha : a t = -8*t := by unfold a; linear_combination t*he
  unfold re at hr
  rw [ha,hb] at hr
  have f : 8-n^2-88*n*t=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h₂)
    linear_combination hr - 64*he
  unfold exceptional₁
  linear_combination (8-n^2+88*n*t)*f + (88*n)^2*he

theorem second_case (h₃ : (3:R)≠0) (hr : re n t=0)
    (ha : a t+44*n=0) : exceptional₂ n=0 := by
  let w := t^2-1
  have he : w^2+72*n^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h₃)
    unfold re b at hr
    unfold w
    linear_combination (a t+44*n)*ha-hr
  have f : (48-72*n^2)*w = 856*n^2-64 := by
    unfold a at ha
    unfold w at he ⊢
    linear_combination (t^3-9*t-44*n)*ha - (t^2-1-15)*he
  unfold exceptional₂
  rw [← f]
  linear_combination (48-72*n^2)^2*he

theorem common_zero (h₂ : (2:R)≠0) (h₃ : (3:R)≠0)
    (hr : re n t=0) (hi : im n t=0) : exceptional₁ n=0 ∨ exceptional₂ n=0 := by
  unfold im at hi
  rcases mul_eq_zero.mp hi with h|h
  · exact Or.inl (first_case h₂ h₃ hr ((mul_eq_zero.mp h).resolve_left h₂))
  exact Or.inr (second_case h₃ hr h)

end

theorem exceptional₁_ne (n : ℤ) : exceptional₁ n ≠ 0 := by
  have no (x : ℤ) : x^2-1944 ≠ 0 := by
    rcases le_or_gt |x| 44 with h|h
    · have := pow_le_pow_left₀ (abs_nonneg x) h 2
      rw [sq_abs] at this
      omega
    have := pow_le_pow_left₀ (show (0:ℤ) ≤ 45 by decide) (show 45 ≤ |x| by omega) 2
    rw [sq_abs] at this
    omega
  rw [show exceptional₁ n=((n-44)^2-1944)*((n+44)^2-1944) by unfold exceptional₁; ring]
  exact mul_ne_zero (no _) (no _)

theorem exceptional₂_ne (n : ℤ) : exceptional₂ n ≠ 0 := by
  have h : 856*n^2-64 ≠ 0 := by omega
  unfold exceptional₂
  exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity))

#print axioms common_zero
#print axioms exceptional₁_ne
#print axioms exceptional₂_ne

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply
