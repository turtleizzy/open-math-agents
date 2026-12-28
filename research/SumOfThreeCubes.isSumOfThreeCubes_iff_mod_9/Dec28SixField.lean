import Dec28SixTrace

/-! The field test for the coefficient and the denominator at the same time. -/
namespace ThreeCubesResearch.Sixth

variable {K : Type*} [Field K] {a b t n v : K}

theorem from_cube (h : t=n*v^3) (hv : v≠0) (e : ∃ x : K, x^3=t) :
    ∃ y : K, y^3=n := by
  obtain ⟨x,hx⟩ := e
  exact ⟨x/v,by rw [div_pow,hx,h,mul_div_cancel_right₀ _ (pow_ne_zero 3 hv)]⟩

theorem zero_den (e : 114^3*t^2-1=0) : ∃ x : K, x^3=t := by
  refine ⟨114*t,?_⟩
  linear_combination t*e

theorem from_six (ha : a=2268*t) (hb : b=114^3*t^2-1) (hu : a≠0)
    (e : a^6=b^6) : ∃ x : K, x^3=114^3*t := by
  let w := b/a
  have hw : w^6=1 := by
    unfold w
    rw [div_pow,←e,div_self (pow_ne_zero 6 hu)]
  have eq : w*(2268*t)=114^3*t^2-1 := by
    rw [←ha,←hb]
    exact div_mul_cancel₀ _ hu
  apply cube_six hw
  linear_combination -(114:K)^3*eq

theorem detect (ha : a=2268*t) (hb : b=114^3*t^2-1) (hu : a≠0)
    (hr : (114:K)≠0) (e : b*(a^6-b^6)=0) : ∃ x : K, x^3=t := by
  rcases mul_eq_zero.mp e with eb|ef
  · exact zero_den (hb.symm.trans eb)
  exact from_cube (mul_comm (114^3) t) hr (from_six ha hb hu (sub_eq_zero.mp ef))

#print axioms detect

end ThreeCubesResearch.Sixth
