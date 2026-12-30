import Dec30LadderChain

/-! Two polynomial identities for a projective height bound. -/
namespace ThreeCubesResearch.Ladder

open Polynomial
variable {P Q : ℚ[X]} {u : ℕ}

theorem quo_bound (p : 0< P.natDegree) (b : P.natDegree≤ u) :
    (X^u/P).natDegree+P.natDegree≤ u := by
  have ne : P≠0 := by intro e;simp [e] at p
  by_cases v : X^u/P=0
  · simpa [v] using b
  have e : P*(X^u/P)=X^u-X^u%P := eq_sub_of_add_eq (EuclideanDomain.div_add_mod _ _)
  rw [add_comm,←natDegree_mul ne v,e]
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow u).le
    ((natDegree_mod_lt _ p.ne').le.trans b))

/-- If either coordinate has degree at least two, Bézout gives two
forms representing 1 and X^(l+2) with the same coefficient bounds. -/
theorem two_forms (h : IsCoprime P Q) (z : 2≤ P.natDegree ∨ 1≤ Q.natDegree) :
    ∃ (l : ℕ) (A B U V : ℚ[X]),
      A*P+B*Q=1 ∧ U*P+V*Q=X^(l+2) ∧ A.natDegree≤ l ∧ B.natDegree≤ l+1 ∧
      U.natDegree≤ l ∧ V.natDegree≤ l+1 := by
  obtain ⟨A,B,e⟩ := h
  let l := A.natDegree+B.natDegree+P.natDegree+Q.natDegree
  have la : A.natDegree+P.natDegree≤ l ∧ A.natDegree+Q.natDegree≤ l ∧
      B.natDegree+P.natDegree≤ l ∧ B.natDegree+Q.natDegree≤ l := by unfold l;omega
  refine ⟨l,A,B,?_⟩
  rcases z with p|q
  · let R := X^(l+2)%P
    have hd := quo_bound (show 0< P.natDegree by omega) (show P.natDegree≤ l+2 by omega)
    have dr : R.natDegree< P.natDegree := natDegree_mod_lt _ (by omega)
    refine ⟨X^(l+2)/P+A*R,B*R,e,?_,by omega,by omega,?_,?_⟩
    · have : P*(X^(l+2)/P)+R=X^(l+2) := EuclideanDomain.div_add_mod _ _
      linear_combination R*e + this
    · exact (natDegree_add_le _ _).trans
        (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    · exact natDegree_mul_le.trans (by omega)
  · let R := X^(l+2)%Q
    have hd := quo_bound (show 0< Q.natDegree by omega) (show Q.natDegree≤ l+2 by omega)
    have dr : R.natDegree< Q.natDegree := natDegree_mod_lt _ (by omega)
    refine ⟨A*R,X^(l+2)/Q+B*R,e,?_,by omega,by omega,?_,?_⟩
    · have : Q*(X^(l+2)/Q)+R=X^(l+2) := EuclideanDomain.div_add_mod _ _
      linear_combination R*e + this
    · exact natDegree_mul_le.trans (by omega)
    · exact (natDegree_add_le _ _).trans
        (max_le (by omega) (natDegree_mul_le.trans (by omega)))

#print axioms two_forms

end ThreeCubesResearch.Ladder
