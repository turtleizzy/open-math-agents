import Dec27StepBad

/-! Shift polynomials and the multiplicity hypothesis for each nontrivial product. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {A B : K}

def shift (A B : K) (i : Powers) : K[X] :=
  (X-C 0)^i.1.val * (X-C A)^i.2.1.val * (X-C B)^i.2.2.val

theorem shift_ne (A B : K) (i : Powers) : shift A B i≠0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 0))
    (pow_ne_zero _ (X_sub_C_ne_zero A))) (pow_ne_zero _ (X_sub_C_ne_zero B))

theorem shift_deg (A B : K) (i : Powers) : (shift A B i).natDegree≤6 := by
  unfold shift
  refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  omega

theorem shift_mult (hA : A≠0) (hB : B≠0) (hAB : A≠B)
    (i : Powers) (hi : i≠0) : ∃ a, ¬3∣rootMultiplicity a (shift A B i) := by
  classical
  have mult (a : K) : rootMultiplicity a (shift A B i) =
      i.1.val*(if a=0 then 1 else 0) + i.2.1.val*(if a=A then 1 else 0) +
        i.2.2.val*(if a=B then 1 else 0) := by
    have hn := shift_ne A B i
    have hl := mul_ne_zero (pow_ne_zero i.1.val (X_sub_C_ne_zero (0:K)))
      (pow_ne_zero i.2.1.val (X_sub_C_ne_zero A))
    unfold shift at hn ⊢
    rw [rootMultiplicity_mul hn,rootMultiplicity_mul hl,mult_power (X_sub_C_ne_zero _),
      mult_power (X_sub_C_ne_zero _),mult_power (X_sub_C_ne_zero _)]
    simp only [rootMultiplicity_X_sub_C]
  by_cases e : i.1.val=0
  · by_cases j : i.2.1.val=0
    · have k : i.2.2.val≠0 := fun g => hi (Prod.ext (Fin.ext e) (Prod.ext (Fin.ext j) (Fin.ext g)))
      refine ⟨B,?_⟩
      simp only [mult,hB,hAB.symm,if_false,if_true,mul_zero,add_zero,zero_add,mul_one]
      omega
    · refine ⟨A,?_⟩
      simp only [mult,hA,hAB,if_false,if_true,mul_zero,add_zero,zero_add,mul_one]
      omega
  · refine ⟨0,?_⟩
    simp only [mult,hA.symm,hB.symm,if_false,if_true,mul_zero,add_zero,mul_one]
    omega

theorem shift_eval (A B x : K) (i : Powers) (m : ℕ) :
    (shift A B i).eval x^m=(x^m)^i.1.val*((x-A)^m)^i.2.1.val*((x-B)^m)^i.2.2.val := by
  have h (t : K) (l : ℕ) : (t^l)^m=(t^m)^l := by rw [←pow_mul,mul_comm,pow_mul]
  simp only [shift,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_zero,mul_pow]
  rw [h _ i.1.val,h _ i.2.1.val,h _ i.2.2.val]

#print axioms shift_mult
#print axioms shift_eval
end
end ThreeCubesResearch.CubicStep
