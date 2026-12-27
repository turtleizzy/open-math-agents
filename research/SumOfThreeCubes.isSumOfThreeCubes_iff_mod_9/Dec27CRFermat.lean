import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.Tactic

/-! The leading vectors on a face with vanishing cubic are proportional.
This uses polynomial Fermat in arbitrary characteristic different from three. -/

namespace ThreeCubesResearch.CubicReturn
open Polynomial
variable {K : Type*} [Field K] {A B C₀ : K[X]}

private theorem divided (a : A ≠ 0) (b : B ≠ 0) (h : A^3 + B^3 = 0) :
    ∃ D P Q : K[X], A=P*D ∧ B=Q*D ∧ IsUnit P ∧ IsUnit Q := by
  classical
  let D := gcd A B
  let P := A / D
  let Q := B / D
  have ed : D ≠ 0 := gcd_ne_zero_of_left a
  have eP : A = D*P := (EuclideanDomain.mul_div_cancel' ed (gcd_dvd_left A B)).symm
  have eQ : B = D*Q := (EuclideanDomain.mul_div_cancel' ed (gcd_dvd_right A B)).symm
  have c : IsCoprime P Q := isCoprime_div_gcd_div_gcd b
  have hf : P^3+Q^3=0 := by
    apply (mul_eq_zero.mp (show D^3*(P^3+Q^3)=0 by
      rw [mul_add,←mul_pow,←mul_pow,show D*P=A from eP.symm,show D*Q=B from eQ.symm]
      exact h)).resolve_left (pow_ne_zero 3 ed)
  refine ⟨D,P,Q,eP.trans (mul_comm _ _),eQ.trans (mul_comm _ _),
    (c.pow_right (n:=3)).isUnit_of_dvd ?_,(c.symm.pow_right (n:=3)).isUnit_of_dvd ?_⟩
  · exact ⟨-P^2,by linear_combination hf⟩
  · exact ⟨-Q^2,by linear_combination hf⟩

theorem face_pair (ch : (3:K) ≠ 0) (e : A^3+B^3+C₀^3=0) (i j : ℕ) :
    A.coeff i * B.coeff j = A.coeff j * B.coeff i := by
  classical
  by_cases a : A=0
  · simp [a]
  by_cases b : B=0
  · simp [b]
  obtain ⟨D,P,Q,ea,eb,ep,eq⟩ :
      ∃ D P Q : K[X], A=P*D ∧ B=Q*D ∧ IsUnit P ∧ IsUnit Q := by
    by_cases c : C₀ = 0
    · exact divided a b (by simpa [c] using e)
    have ch' : ((3:ℕ) : K) ≠ 0 := by simpa using ch
    obtain ⟨D,P,Q,_,⟨ea,eb,_⟩,ep,eq,_⟩ :=
      fermatLastTheoremWith'_polynomial (by decide : 3≤3) ch'
        A B (-C₀) a b (neg_ne_zero.mpr c) (by linear_combination e)
    exact ⟨D,P,Q,ea,eb,ep,eq⟩
  obtain ⟨p,_,hp⟩ := Polynomial.isUnit_iff.mp ep
  obtain ⟨q,_,hq⟩ := Polynomial.isUnit_iff.mp eq
  rw [ea,eb,←hp,←hq]
  simp only [coeff_C_mul]
  ring

#print axioms face_pair
end ThreeCubesResearch.CubicReturn
