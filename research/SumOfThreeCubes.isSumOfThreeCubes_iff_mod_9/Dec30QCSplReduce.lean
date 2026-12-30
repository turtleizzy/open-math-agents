import Dec30QCSftBase

/-! Reduction of positive binary quadratic forms of discriminant minus fifteen. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

def Hit (a b c : ℤ) : Prop :=
  ∃ x y : ℤ, a*x^2+b*x*y+c*y^2=1 ∨ a*x^2+b*x*y+c*y^2=5

theorem shift (j : ℤ) (h : Hit (a*j^2+b*j+c) (b+2*a*j) a) : Hit a b c := by
  obtain ⟨x,y,e⟩ := h
  refine ⟨j*x+y,x,?_⟩
  rcases e with e|e
  · exact Or.inl (by linear_combination e)
  · exact Or.inr (by linear_combination e)

theorem choose (b : ℤ) (ha : 0 < a) :
    ∃ j : ℤ, -a ≤ b+2*a*j ∧ b+2*a*j < a := by
  have h : 0 < 2*a := by omega
  have v := Int.emod_nonneg (b+a) h.ne'
  have w := Int.emod_lt_of_pos (b+a) h
  refine ⟨-((b+a)/(2*a)),?_⟩
  rw [mul_neg,←sub_eq_add_neg]
  rw [Int.emod_def] at v w
  omega

theorem reduce {a b c : ℤ} (ha : 0 < a) (hd : 4*a*c-b^2=15) : Hit a b c := by
  by_cases h₁ : a=1
  · exact ⟨1,0,Or.inl (by simp [h₁])⟩
  obtain ⟨j,l,h⟩ := choose b ha
  let t := b+2*a*j
  let s := a*j^2+b*j+c
  have ht : -a ≤ t ∧ t < a := ⟨l,h⟩
  have e : 4*s*a-t^2=15 := by dsimp only [s,t]; linear_combination hd
  have hs : 0 < s := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonpos_of_nonneg bad ha.le]
  apply shift j
  change Hit s t a
  by_cases h₂ : a=2
  · have ht₁ : -2 ≤ t := by omega
    have ht₂ : t < 2 := by omega
    rw [h₂] at e ⊢
    interval_cases t
    · norm_num at e; omega
    · exact ⟨1,-1,Or.inr (by norm_num at e ⊢; omega)⟩
    · norm_num at e; omega
    · exact ⟨1,1,Or.inr (by norm_num at e ⊢; omega)⟩
  have h₃ : 3 ≤ a := by omega
  have sz : s < a := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left bad ha.le,
      mul_nonneg (show 0 ≤ a-t by omega) (show 0 ≤ a+t by omega)]
  exact reduce hs e
termination_by a.toNat
decreasing_by omega

#print axioms reduce

end Spl

end ThreeCubesResearch.QC
