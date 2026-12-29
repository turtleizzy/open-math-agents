import Mathlib

/-! A rectangular block congruence makes a small square minor vanish. -/
namespace ThreeCubesResearch.ICN.Graph

open Matrix Finset

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem det_divisor (X : Matrix (m ⊕ n) m ℤ) (P : Matrix m n ℤ)
    (W : Matrix (m ⊕ n) n ℤ) (B : ℤ) :
    B^(Fintype.card n) ∣ (X.fromCols (X*P+B•W)).det := by
  have id : X.fromCols (X*P+B•W) =
      X.fromCols W * fromBlocks (1 : Matrix m m ℤ) P 0 (B•(1 : Matrix n n ℤ)) := by
    rw [fromCols_mul_fromBlocks]
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.mul_one,Matrix.mul_zero,add_zero]
  rw [id,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,det_smul,det_one,mul_one]
  exact dvd_mul_left _ _

theorem det_bound {X : Matrix (m ⊕ n) m ℤ} {Y : Matrix (m ⊕ n) n ℤ} {A C : ℤ}
    (ha : 0 ≤ A) (_hc : 0 ≤ C)
    (hx : ∀ i j, |X i j| ≤ A) (hy : ∀ i j, |Y i j| ≤ C) :
    |(X.fromCols Y).det| ≤
      Fintype.card (Equiv.Perm (m ⊕ n)) * (A^(Fintype.card m) * C^(Fintype.card n)) := by
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (σ : Equiv.Perm (m ⊕ n)) :
      |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, X.fromCols Y (σ i) i| ≤
        A^(Fintype.card m) * C^(Fintype.card n) := by
    rw [abs_mul,Fintype.prod_sum_type,abs_mul,Finset.abs_prod,Finset.abs_prod]
    have sq : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with p|p <;> simp [p]
    rw [sq,one_mul]
    apply mul_le_mul
    · simpa using (prod_le_prod (s:=univ) (f:=fun j : m => |X (σ (.inl j)) j|)
        (g:=fun _ => A) (fun _ _ => abs_nonneg _) (fun j _ => hx _ _))
    · simpa using (prod_le_prod (s:=univ) (f:=fun j : n => |Y (σ (.inr j)) j|)
        (g:=fun _ => C) (fun _ _ => abs_nonneg _) (fun j _ => hy _ _))
    · exact prod_nonneg (fun _ _ => abs_nonneg _)
    · positivity
  simpa using (sum_le_sum (s:=univ) (fun σ _ => h σ))

theorem vanish {X : Matrix (m ⊕ n) m ℤ} {Y : Matrix (m ⊕ n) n ℤ} {A C B : ℤ}
    (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hx : ∀ i j, |X i j| ≤ A) (hy : ∀ i j, |Y i j| ≤ C)
    (P : Matrix m n ℤ) (W : Matrix (m ⊕ n) n ℤ) (hyx : Y = X*P+B•W)
    (fit : Fintype.card (Equiv.Perm (m ⊕ n)) * (A^(Fintype.card m) * C^(Fintype.card n))
      < B^(Fintype.card n)) : (X.fromCols Y).det = 0 := by
  by_contra ne
  have h1 := det_bound ha hc hx hy
  rw [hyx] at ne h1
  have h2 := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr (det_divisor X P W B))
  exact (not_lt_of_ge (h2.trans h1)) fit

#print axioms det_divisor
#print axioms det_bound
#print axioms vanish

end ThreeCubesResearch.ICN.Graph
