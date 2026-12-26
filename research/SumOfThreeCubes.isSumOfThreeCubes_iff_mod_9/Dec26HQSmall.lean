import Dec26HQCoeff
import Mathlib.Tactic.NormNum

/-! The trace polynomial has degree at most two. -/
namespace ThreeCubesResearch.QuarticTrace

variable {a b c e f l j m : ℚ}

private theorem small_even (h : Coeff a 0 c 0 0 f l j m) :
    (∃ w : ℚ, m=w^3) ∨ (∃ w : ℚ, m=3*w^2) := by
  have h4 : 4*f^2=c^2 := by linear_combination h.four
  by_cases hf : f=0
  · have hc : c=0 := sq_eq_zero_iff.mp (by rw [←h4,hf]; ring)
    subst c
    exact Or.inr ⟨j,by linear_combination -h.zero/64⟩
  have hl : l=0 := by
    apply mul_left_cancel₀ hf
    linear_combination -h.three/48
  have hj : j=a*f := by
    apply mul_left_cancel₀ hf
    rw [hl] at h
    linear_combination h.two/16 - a*h4/4
  exact Or.inl ⟨-c, by linear_combination -h.zero/64+3*(j+a*f)*hj+3*a^2*h4/4⟩

private theorem small_odd (h : Coeff a b 0 0 0 f l j m) (hb : b ≠ 0) :
    ∃ w : ℚ, m=w^3 := by
  have h4 : a*b^2+4*f^2=0 := by linear_combination h.four
  have h3 : b^3+48*f*l=0 := by linear_combination -h.three
  have hl : l≠0 := by
    intro he
    apply pow_ne_zero 3 hb
    linear_combination h3-48*f*he
  have hj : j=9*a*f := by
    apply mul_left_cancel₀ hl
    linear_combination -h.one/16-3*a*h3/16
  have hl2 : l^2=4*a^2*b^2 := by
    linear_combination h.two/8-2*f*hj-9*a*h4/2
  have hb2 : b^2+2304*a^3=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hb)
    linear_combination (b^3-48*f*l)*h3+2304*f^2*hl2+2304*a^2*b^2*h4
  refine ⟨96*a^2,?_⟩
  linear_combination -h.zero/64+3*(j+9*a*f)*hj+243*a^2*h4/4+
    (9*b^2/64-384*a^3)*hb2

theorem small {d : ℚ} (h : Coeff a b c d 0 f l j m) :
    (∃ w : ℚ, m=w^3) ∨ (∃ w : ℚ, m=3*w^2) := by
  have hd : d=0 := by linear_combination -h.six/2
  subst d
  by_cases hb : b=0
  · subst b
    exact small_even h
  have hc : c=0 := by
    apply mul_left_cancel₀ hb
    linear_combination h.five
  subst c
  exact Or.inl (small_odd h hb)

#print axioms small
end ThreeCubesResearch.QuarticTrace
