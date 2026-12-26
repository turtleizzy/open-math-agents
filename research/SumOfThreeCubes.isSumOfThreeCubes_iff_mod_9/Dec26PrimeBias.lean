import Dec26PrimeProducts

/-! From the squared norm of the distinct-prime test, bound the number
and the weighted contribution of biased character rows. -/
namespace ThreeCubesResearch.PrimeProducts
open Finset

variable {ι κ : Type*}

/-- A finite large-values bound. For a family of characters on the
prime list s take f to be the array of their signatures. -/
theorem bad_bound (s : Finset ι) (t : Finset κ) (f : κ → ι → ℝ) (k : ℕ)
    (hf : ∀ j ∈ t, ∀ i ∈ s, f j i ^ 3 = f j i)
    {D B : ℝ} (hD : 0<D) (hk : 4*(s.card:ℝ)*(k:ℝ) ≤ D^2)
    (energy : ∑ j ∈ t, (∑ a ∈ powersetCard k s, ∏ i ∈ a, f j i)^2 ≤ B) :
    ((t.filter (fun j => D ≤ |∑ i ∈ s, f j i|)).card:ℝ) * ((D/2)^k)^2 ≤
      (k.factorial:ℝ)^2 * B := by
  classical
  let bad := t.filter (fun j => D ≤ |∑ i ∈ s, f j i|)
  let E := fun j => ∑ a ∈ powersetCard k s, ∏ i ∈ a, f j i
  have hv : ∀ j ∈ bad, (D/2)^k ≤ (k.factorial:ℝ)*|E j| := by
    intro j hj
    obtain ⟨ht,he⟩ := mem_filter.mp hj
    have n : (∑ i ∈ s, f j i ^ 2) ≤ (s.card:ℝ) := by
      calc
        _ ≤ ∑ _i ∈ s, (1:ℝ) := by
          apply sum_le_sum
          intro i hi
          have hc := hf j ht i hi
          have z : f j i*(f j i-1)*(f j i+1)=0 := by linear_combination hc
          rcases mul_eq_zero.mp z with h|h
          · rcases mul_eq_zero.mp h with h|h <;> nlinarith
          · nlinarith
        _ = _ := by simp
    have hne : (∑ i ∈ s, f j i) ≠ 0 := abs_pos.mp (lt_of_lt_of_le hD he)
    have hsq : D^2 ≤ (∑ i ∈ s, f j i)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hD.le he 2
    have hnk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n (by norm_num : (0:ℝ)≤4))
      (Nat.cast_nonneg (α:=ℝ) k)
    exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ)≤2)) k).trans
      (products_lower s (f j) (hf j ht) hne (hnk.trans (hk.trans hsq)))
  calc
    _ = ∑ _j ∈ bad, ((D/2)^k)^2 := by simp [bad]
    _ ≤ ∑ j ∈ bad, (k.factorial:ℝ)^2 * (E j)^2 := by
      apply sum_le_sum
      intro j hj
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) (hv j hj) 2
    _ ≤ ∑ j ∈ t, (k.factorial:ℝ)^2 * (E j)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left energy (by positivity)

/-- A bound simultaneously valid for all nonnegative weights below C. -/
theorem small_and_large (t : Finset κ) (w a : κ → ℝ)
    {C X D S : ℝ} (hC : 0≤C) (hX : 0≤X) (hD : 0≤D)
    (hw : ∀ j ∈ t, 0 ≤ w j ∧ w j ≤ C) (ha : ∀ j ∈ t, |a j| ≤ X)
    (hb : ((t.filter (fun j => D ≤ |a j|)).card:ℝ) ≤ S) :
    |∑ j ∈ t, w j * a j| ≤ D * (∑ j ∈ t, w j) + S*C*X := by
  classical
  calc
    _ ≤ ∑ j ∈ t, |w j*a j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ t, (D*w j + if D ≤ |a j| then C*X else 0) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨n,u⟩ := hw j hj
      rw [abs_mul,abs_of_nonneg n]
      split
      · exact le_add_of_nonneg_of_le (mul_nonneg hD n) (mul_le_mul u (ha j hj) (abs_nonneg _) hC)
      · rw [add_zero,mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) n
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hC) hX)

end ThreeCubesResearch.PrimeProducts
