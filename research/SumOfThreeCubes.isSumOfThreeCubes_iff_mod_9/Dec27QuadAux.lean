import Dec27QuadOperator

/-! The simultaneous linear conditions and degree bounds for a quadratic character fiber. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Module Polynomial
noncomputable section

variable {K : Type*} [Field K] {p a b m : ℕ}

private theorem constraints {ι : Type*} [Fintype ι] (L : ℕ → ι → K[X]) (d B : ℕ)
    (hd : d*B < Fintype.card ι) (hL : ∀ k<d, ∀ i, (L k i).natDegree < B) :
    ∃ c : ι → K, c ≠ 0 ∧ ∀ k<d, (∑ i, C (c i)*L k i) = 0 := by
  let F : (ι → K) →ₗ[K] ((Fin d × Fin B) → K) := {
    toFun := fun c j => ∑ i, c i*(L j.1.val i).coeff j.2.val
    map_add' := by
      intro u v
      funext j
      simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro r u
      funext j
      simp [Finset.mul_sum,mul_assoc] }
  have hr : finrank K ((Fin d × Fin B) → K)<finrank K (ι → K) := by
    simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin] using hd
  obtain ⟨c,hc,h⟩ := exists_ne_zero_solution_of_finrank_lt F hr
  refine ⟨c,hc,?_⟩
  intro k hk
  ext n
  rw [finsetSum_coeff,coeff_zero]
  simp only [coeff_C_mul]
  by_cases hn : n<B
  · exact congrFun h (⟨k,hk⟩,⟨n,hn⟩)
  · apply Finset.sum_eq_zero
    intro i _
    rw [coeff_eq_zero_of_natDegree_lt ((hL k hk i).trans_le (not_lt.mp hn)),mul_zero]

theorem deg_aux (f : K[X]) (x : K) (i : Index a b) (hm : p=2*m+1) (hb : b=8)
    (hf : f.natDegree≤6) : (auxTerm p m x f i).natDegree ≤ a+10*p := by
  unfold auxTerm
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_)
  rw [natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X_sub_C,mul_one,
    mul_one]
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left m (show i.1.val≤1 by omega)) hf
  have h' := Nat.mul_le_mul_right p (show i.2.1.val≤7 by omega)
  omega

private theorem deg_twist (f P : K[X]) (l k : ℕ) (hf : f.natDegree≤6) :
    ((twist f l)^[k] P).natDegree ≤ P.natDegree+6*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold twist at *
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le ((fun Q : K[X] =>
        f*derivative Q+C (l:K)*derivative f*Q)^[k] P)
      omega
    · refine natDegree_mul_le.trans ?_
      have := (natDegree_C_mul_le (l:K) (derivative f)).trans (natDegree_derivative_le f)
      omega

private theorem deg_low (f : K[X]) (x u : K) (m k : ℕ) (i : Index a b)
    (hf : f.natDegree≤6) : (lowTerm p m f x u k i).natDegree < a+b+6*k := by
  unfold lowTerm
  refine natDegree_mul_le.trans_lt (lt_of_le_of_lt
    (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (deg_twist _ _ _ _ hf) le_rfl)) le_rfl) ?_)
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_C]
  omega

theorem low_solution (f : K[X]) (x u : K) (m : ℕ) (hf : f.natDegree≤6) (ha : a=200)
    (hb : b=8) :
    ∃ c : Index a b → K, c≠0 ∧ ∀ k<11, (∑ i, C (c i)*lowTerm p m f x u k i)=0 := by
  apply constraints (fun k => lowTerm p m f x u k) 11 (a+b+6*11)
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,ha,hb]
    decide
  · intro k hk i
    exact (deg_low _ _ _ _ k i hf).trans_le (by omega)

#print axioms low_solution
#print axioms deg_aux
end
end ThreeCubesResearch.CubicStep.Quad
