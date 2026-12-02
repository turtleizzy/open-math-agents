import SquarefreeBonferroniMargin

/-! Finite independent-model main term for the blocked quantitative squarefree sieve. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

noncomputable def blockUpper (xs : List ℝ) (j : ℕ) := truncation xs (2*(3+j))
noncomputable def blockTail (xs : List ℝ) (j : ℕ) := elementary xs (7+2*j)

theorem block_ratio (xs : List ℝ) (j : ℕ) (good : ∀x∈xs, 0≤x ∧ x≤1/211)
    (mass : xs.sum≤21/10) : blockTail xs j / blockUpper xs j ≤ (83/10)*tailTerm j := by
  have u := block_reciprocal xs good mass (3+j)
  have f := factorial_bound xs (fun x hx => (good x hx).1) (7+2*j)
  have sm := pow_le_pow_left₀ (List.sum_nonneg fun x hx => (good x hx).1) mass (7+2*j)
  have posF : (0:ℝ)<((7+2*j).factorial:ℝ) := by exact_mod_cast (7+2*j).factorial_pos
  have e : blockTail xs j ≤ tailTerm j := (le_div_iff₀ posF).mpr (by
    dsimp [blockTail];linarith)
  change (10/83:ℝ)<blockUpper xs j at u
  have up : 0<blockUpper xs j := by linarith
  have tpos : 0≤tailTerm j := by dsimp [tailTerm];positivity
  apply (div_le_iff₀ up).mpr
  exact e.trans (by nlinarith [mul_nonneg tpos (le_of_lt (sub_pos.mpr u))])

theorem blocked_main_term (N : ℕ) (xs : ℕ→Fin 3→List ℝ)
    (good : ∀j<N, ∀i, ∀x∈xs j i, 0≤x ∧ x≤1/211)
    (mass : ∀j<N, ∀i, (xs j i).sum≤21/10) :
    (1/20:ℝ)*(∏ j∈range N, ∏ i:Fin 3, survival (xs j i)) ≤
    (∏ j∈range N, ∏ i:Fin 3, blockUpper (xs j i) j)*
      (1-∑ j∈range N, ∑ i:Fin 3, blockTail (xs j i) j / blockUpper (xs j i) j) := by
  have ratios : (∑j∈range N,∑i:Fin 3,blockTail (xs j i) j / blockUpper (xs j i) j) ≤
      3*(83/10:ℝ)*∑j∈range N,tailTerm j := by
    calc _ ≤ ∑j∈range N,∑_i:Fin 3,(83/10)*tailTerm j := by
           apply sum_le_sum;intro j hj
           apply sum_le_sum;intro i _
           exact block_ratio _ _ (good j (mem_range.mp hj) i) (mass j (mem_range.mp hj) i)
         _ = _ := by simp [mul_sum,mul_assoc]
  have su (j : ℕ) (hj:j<N) (i : Fin 3) : 0≤survival (xs j i) :=
    (Real.exp_pos _).le.trans (survival_exp _ (good j hj i))
  have maj (j : ℕ) (hj:j<N) (i : Fin 3) : survival (xs j i) ≤ blockUpper (xs j i) j :=
    (model_block _ (fun x hx => ⟨(good j hj i x hx).1,(good j hj i x hx).2.trans (by norm_num)⟩) _).1
  have p : (∏ j∈range N,∏ i:Fin 3,survival (xs j i)) ≤
      ∏ j∈range N,∏i:Fin 3,blockUpper (xs j i) j := by
    apply prod_le_prod (fun j hj => prod_nonneg (fun i _ => su j (mem_range.mp hj) i))
    intro j hj
    exact prod_le_prod (fun i _ => su j (mem_range.mp hj) i) (fun i _ => maj j (mem_range.mp hj) i)
  have n : 0≤∏j∈range N,∏i:Fin 3,blockUpper (xs j i) j :=
    (prod_nonneg (fun j hj => prod_nonneg (fun i _ => su j (mem_range.mp hj) i))).trans p
  rw [mul_comm (1/20:ℝ)]
  exact (mul_le_mul_of_nonneg_right p (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (by linarith [grouped_margin N]) n)

#print axioms blocked_main_term
end ThreeCubesResearch.SquarefreeBonferroni
