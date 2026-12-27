import Dec27Cusp

/-! An exact return with integer total and third factor forces
all the auxiliary inputs of the quadratic chart to be integers. -/

namespace ThreeCubesResearch.Cusp
open Polynomial

variable {a b x y V : ℚ} {n S z : ℤ}

noncomputable def tail (n S z : ℤ) : ℤ[X] :=
    C (3*z*(2*S-z)^2)*(X^3-C n) +
      (C (3*S)*X^2-C (2*n))*(2*X^3-(C (3*S)*X^2-C (2*n)))

theorem sextic (h : Chart a b n S V x y z) (he : x+y+z = 2*(S:ℚ)) :
    a^6 = aeval a (tail n S z) := by
  have u := h.exact.mp he
  unfold T at u
  simp [tail, map_ofNat]
  linear_combination (3*b*(2*S-z) + (3*a^2*S-a^3-2*n))*(-u) -
    3*(2*S-z)^2*h.third

theorem Chart.intA (h : Chart a b n S V x y z) (he : x+y+z = 2*(S:ℚ)) :
    ∃ A : ℤ, (A : ℚ) = a := by
  have h5 : (tail n S z).natDegree ≤ 5 := by unfold tail; compute_degree!
  have h6 : (tail n S z).degree < (6 : ℕ) :=
    lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le h5)
  have hi : IsIntegral ℤ a := by
    refine ⟨_,monic_X_pow_sub h6,?_⟩
    change aeval a (X^6-tail n S z) = 0
    simp only [map_sub,map_pow,aeval_X,sub_eq_zero]
    exact sextic h he
  simpa using IsIntegrallyClosed.isIntegral_iff.mp hi

theorem squareIntegral {c : ℚ} {d : ℤ} (h : c^2 = (d:ℚ)) : ∃ A : ℤ, (A : ℚ) = c := by
  have hi : IsIntegral ℤ c := by
    apply IsIntegral.of_pow (by decide : 0<2)
    rw [h]
    exact isIntegral_algebraMap
  simpa using IsIntegrallyClosed.isIntegral_iff.mp hi

theorem Chart.intAux (h : Chart a b n S V x y z) (he : x+y+z = 2*(S:ℚ)) :
    ∃ A B D W : ℤ, (A:ℚ) = a ∧ (B:ℚ) = b ∧ (W:ℚ) = V ∧
      A^3-n = 3*D ∧ B^2=D*z ∧ (A^2-2*B)*S=A^3-2*D-B*z ∧
      W^2=9*A^4-12*D*(2*A+S) := by
  obtain ⟨A,rfl⟩ := h.intA he
  have u := h.exact.mp he
  unfold T at u
  obtain ⟨U,e⟩ := squareIntegral (c := 3*b) (d := 3*((A^3-n)*z)) (by
    push_cast
    linear_combination -3*h.third)
  have hU : U^2=3*((A^3-n)*z) := by
    suffices (U:ℚ)^2=3*((A^3-(n:ℚ))*z) by exact_mod_cast this
    rw [e]
    linear_combination -3*h.third
  have p : Prime (3:ℤ) := by norm_num
  obtain ⟨B,hB⟩ := p.dvd_of_dvd_pow (show (3:ℤ) ∣ U^2 by rw [hU]; exact dvd_mul_right _ _)
  have hb : (B:ℚ)=b := by rw [hB] at e; push_cast at e; linarith
  subst b
  have hd : A^3-n = 3*(A^2*S-n-B*(2*S-z)) := by
    suffices (A:ℚ)^3-n=3*(A^2*(S:ℚ)-n-B*(2*(S:ℚ)-z)) by exact_mod_cast this
    linear_combination u
  obtain ⟨W,hw⟩ := squareIntegral (c := V) (d := 9*A^4-4*(A^3-n)*(2*A+S)) (by
    push_cast
    exact h.quad)
  subst V
  have hW : W^2=9*A^4-4*(A^3-n)*(2*A+S) := by exact_mod_cast h.quad
  rw [hB] at hU
  refine ⟨A,B,_,W,rfl,rfl,rfl,hd,?_,?_,?_⟩
  · rw [hd] at hU
    nlinarith only [hU]
  · linear_combination -hd
  · rw [hd] at hW
    linear_combination hW

#print axioms Chart.intAux
end ThreeCubesResearch.Cusp
