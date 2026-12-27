import Dec27IDWeightDiv
import Dec27IDWeightMonic

/-! The opposite sign choice for the real part of the relative determinant norm. -/
namespace ThreeCubesResearch.IDWeight

theorem secondary {a : ℤ} {t : ℚ} (ha : a≠0)
    (h : (a:ℚ)^3*(t^3-42*t+85)=85-42*t) : t=0 := by
  let P := t.num
  let Q : ℤ := t.den
  have hc : IsCoprime P Q := t.isCoprime_num_den
  have hQ : Q≠0 := by dsimp [Q]; exact_mod_cast t.den_ne_zero
  have he : (P:ℚ)=t*Q := by dsimp [P,Q]; push_cast; exact t.mul_den_eq_num.symm
  have eq : (a:ℚ)^3*(P^3-42*(P:ℚ)*Q^2+85*(Q:ℚ)^3)=85*(Q:ℚ)^3-42*(P:ℚ)*Q^2 := by
    rw [he]
    linear_combination (Q:ℚ)^3*h
  have hp := primitive_cubic ha hc hQ (by exact_mod_cast eq)
  rw [hp,Int.cast_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (by exact_mod_cast hQ)

theorem minus_test {n b c : ℚ} {a : ℤ} (hn : n≠0) (ha : a≠0)
    (h : (a:ℚ)^3-n*b^3=1) (hr : realPart n a b c= -85*n) :
    a=1 ∧ b=0 ∧ c^3= -85*n := by
  unfold realPart at hr
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have eq : (a:ℚ)^3*((c*b/a^2)^3-42*(c*b/a^2)+85)=85-42*(c*b/a^2) := by
    field_simp
    linear_combination b^3*hr/2 + (-42*c*b*a+85*(a:ℚ)^3+85*n*b^3/2)*h
  have ht := secondary ha eq
  rw [ht] at eq
  have hs : (a:ℚ)=1 := by
    apply (show Odd 3 by decide).pow_injective
    linear_combination eq/85
  have he : a=1 := by exact_mod_cast hs
  subst a
  simp [hn] at h
  subst b
  refine ⟨rfl,rfl,?_⟩
  push_cast at hr
  linear_combination hr/2

#print axioms secondary
#print axioms minus_test

end ThreeCubesResearch.IDWeight
