import Dec29SwitchSmall

/-! Integral combinations of marked pairs, with size and independence. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {A W : Vec} {B : ℕ} {m j z r s w : ℤ}

theorem Mark.plus (a : Mark A W B m j z) (b : Mark A W B r s w)
    (x y : ℤ) : Mark A W B (m*x+r*y) (j*x+s*y) (z*x+w*y) := by
  obtain ⟨u,⟨p,d⟩,⟨q,e⟩,⟨c,f⟩⟩ := a
  obtain ⟨v,⟨h,g⟩,⟨k,l⟩,⟨t,n⟩⟩ := b
  refine ⟨u*x+v*y,⟨p*x+h*y,?_⟩,⟨q*x+k*y,?_⟩,⟨c*x+t*y,?_⟩⟩
  · linear_combination x*d+y*g
  · linear_combination x*e+y*l
  · linear_combination x*f+y*n

theorem free (h : m*s≠j*r) {x y : ℤ} (nz : x≠0 ∨ y≠0) :
    m*x+r*y≠0 ∨ j*x+s*y≠0 := by
  by_contra! d
  rcases nz with a|b
  · apply mul_ne_zero (sub_ne_zero.mpr h) a
    linear_combination s*d.1-r*d.2
  · apply mul_ne_zero (sub_ne_zero.mpr h) b
    linear_combination m*d.2-j*d.1

theorem lin_abs {U V x y : ℤ} (l : |m|≤ U) (u : |r|≤ U) (a : |x|≤ V) (b : |y|≤ V) :
    |m*x+r*y|≤2*U*V := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have p := (abs_nonneg _).trans l
  linarith [mul_le_mul l a (abs_nonneg _) p,mul_le_mul u b (abs_nonneg _) p]

#print axioms Mark.plus
#print axioms free
#print axioms lin_abs

end ThreeCubesResearch.Switch
