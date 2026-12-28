import Dec27GEAngular

/-! Finite local mass after asking for a unit square at one prime. -/
namespace ThreeCubesResearch.Dec27GE.Marks

open Finset

variable {R : Type*} [Field R] {n : R}

/-- Replacing the all-equal triple works in any field away from three. -/
theorem distinct (h₃ : (3 : R) ≠ 0) (hn : n ≠ 0)
    (h : ∃ x y z : R, x^3+y^3+z^3=n) :
    ∃ x y z : R, x^3+y^3+z^3=n ∧ x ≠ y := by
  obtain ⟨x,y,z,h⟩ := h
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      have hx : x ≠ 0 := by intro h0; apply hn; rw [← h,h0]; ring
      refine ⟨4*x,-5*x,4*x,by linear_combination h,?_⟩
      intro he
      apply mul_ne_zero (pow_ne_zero 2 h₃) hx
      linear_combination he
    · exact ⟨x,z,x,by linear_combination h,hxz⟩
  · exact ⟨x,y,z,h,hxy⟩

variable [Fintype R] [DecidableEq R]

theorem mass (h₂ : (2 : R) ≠ 0) (n : R) :
    (∑ x : R, ∑ y : R, ∑ z : R, if x ≠ y ∧ x^3+y^3+z^3=n
      then (1:ℕ) else 0) +
    (∑ d : R, ∑ z : R, if d^3+4*z^3 = 4*n then (1:ℕ) else 0) =
    ∑ x : R, ∑ y : R, ∑ z : R, if x^3+y^3+z^3 = n then (1:ℕ) else 0 := by
  have h4 : (4 : R) ≠ 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num]
    exact mul_ne_zero h₂ h₂
  have he : (∑ d : R, ∑ z : R, if d^3+4*z^3 = 4*n then (1:ℕ) else 0) =
      ∑ x : R, ∑ y : R, ∑ z : R, if x = y ∧ x^3+y^3+z^3=n
        then (1:ℕ) else 0 := by
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 : R) h₂) _ _ fun x => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    change _ = if (2*x)^3+4*z^3 = 4*n then (1:ℕ) else 0
    have h : (2*x)^3 + 4*z^3 = 4*n ↔ x^3+x^3+z^3=n := by
      constructor
      · intro h
        apply mul_left_cancel₀ h4
        linear_combination h
      · intro h
        linear_combination 4*h
    simp [h,ite_and]
  rw [he]
  simp_rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases h : x = y <;> simp [h]

#print axioms distinct
#print axioms mass

end ThreeCubesResearch.Dec27GE.Marks
