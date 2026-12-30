import Dec30SieveVariance

/-! A uniform bound for the product of the local second moments. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable (S : Finset ℕ)

def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

theorem gap_nonneg (h : 2≤ p) : 0≤ gap p := by
  have : (1:ℝ)< p := by exact_mod_cast (show 1< p by omega)
  unfold gap
  positivity

theorem gap_total (k b : ℕ) (h : 2≤ k) (u : k≤ b) :
    ∑ i ∈ Ico k b, gap i ≤ 1/((k:ℝ)-1) := by
  let v := fun i : ℕ => -(1:ℝ)/((i:ℝ)-1)
  have e (i : ℕ) (a : i ∈ Ico k b) : gap i = v (i+1)-v i := by
    have g : (1:ℝ)< i := by exact_mod_cast (show 1< i from lt_of_lt_of_le h (mem_Ico.mp a).1)
    have l : 0<(i:ℝ)-1 := by linarith
    unfold gap v
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [Finset.sum_congr rfl e,Finset.sum_Ico_sub v u]
  have r : (1:ℝ)< b := by exact_mod_cast (show 1< b by omega)
  have s : 0<(b:ℝ)-1 := by linarith
  unfold v
  rw [neg_div,neg_div]
  linarith only [show 0≤1/((b:ℝ)-1) by positivity]

theorem gap_sum (h : Primes S) : ∑ p ∈ S, gap p ≤ 1 := by
  let b := S.sup id + 2
  have sub : S ⊆ Ico 2 b := by
    intro p i
    have u : p≤ S.sup id := le_sup (f:=id) i
    exact mem_Ico.mpr ⟨(h p i).two_le,by unfold b;omega⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun x i _ =>
    gap_nonneg (mem_Ico.mp i).1)).trans ?_
  exact (gap_total 2 b le_rfl (by unfold b;omega)).trans (by norm_num)

theorem costs (h : Primes S) :
    ∏ p ∈ S, price p ≤ 3 / ((∏ p ∈ S, p : ℕ):ℝ) := by
  unfold price
  rw [prod_div_distrib,Nat.cast_prod]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∏ p ∈ S, Real.exp (gap p) := by
      apply Finset.prod_le_prod
      · intro p i
        exact add_nonneg zero_le_one (gap_nonneg (h p i).two_le)
      intro p _
      simpa [add_comm] using Real.add_one_le_exp (gap p)
    _ ≤ 3 := by
      rw [←Real.exp_sum]
      exact (Real.exp_le_exp.mpr (gap_sum S h)).trans (by linarith only [Real.exp_one_lt_d9])

#print axioms gap_total
#print axioms costs

end

end ThreeCubesResearch.Sieve
