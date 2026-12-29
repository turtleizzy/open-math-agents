import Dec29WildStopDivision

/-! Unbounded Frobenius descent for the outer-weight congruence. -/
namespace ThreeCubesResearch.WildStop

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

variable {A B : R} {c : F}

theorem smaller (ha : A.natDegree ≠ 0) (cop : IsCoprime A B)
    (eq : A^3 ∣ B^7 * A^2 - (C c - B)^9) :
    ∃ D E : R, D.natDegree ≠ 0 ∧ D.natDegree < A.natDegree ∧
      IsCoprime D E ∧ D^3 ∣ E^7 * D^2 - (C c - E)^9 := by
  obtain ⟨da, db⟩ := differential ha cop eq
  have dr := remainder ha da db
  have hl : A ∣ B - B % A := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have he := change_second hl eq
  have hd := congrArg natDegree (expand_contract 3 da (by decide))
  rw [natDegree_expand] at hd
  refine ⟨contract 3 A, contract 3 (B%A), by omega, by omega, ?_, ?_⟩
  · apply (isCoprime_expand (by decide : 3 ≠ 0)).mp
    rw [expand_contract 3 da (by decide), expand_contract 3 dr (by decide)]
    exact next_coprime cop
  · apply reflect
    simpa only [map_pow, map_sub, map_mul, expand_C, expand_contract 3 da (by decide),
      expand_contract 3 dr (by decide)] using he

/-- No pair of coprime polynomials over the field of three elements
satisfies this divisibility with a nonconstant first polynomial. -/
theorem stop (cop : IsCoprime A B) (eq : A^3 ∣ B^7 * A^2 - (C c - B)^9) :
    A.natDegree = 0 := by
  generalize hn : A.natDegree = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h j ih =>
    by_contra hj
    obtain ⟨D, E, hD, lt, hco, hde⟩ := smaller (hn.symm ▸ hj) cop eq
    apply hD
    exact ih _ (lt.trans_eq hn) hco hde rfl

#print axioms smaller
#print axioms stop

end ThreeCubesResearch.WildStop
