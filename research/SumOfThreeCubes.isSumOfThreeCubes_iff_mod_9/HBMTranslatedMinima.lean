import HBMTranslatedDiscrepancy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Finite averaging lemmas for shortest nonzero vectors of congruence
lattices. The eventual application has one index for each good prime and
each root of a binary cubic at that prime. -/
namespace ThreeCubesResearch.HBMTranslatedMinima
open Finset

private def step (j : ℕ) : ℚ := 1/(j+1:ℚ)-1/(j+2:ℚ)

private theorem step_eq (j : ℕ) : step j=1/((j+1:ℚ)*(j+2:ℚ)) := by
  unfold step
  field_simp
  ring

private theorem step_nonnegative (j : ℕ) : 0≤step j := by rw [step_eq]; positivity

private theorem individual (h T : ℕ) (positive : 0<h) :
    1/(h:ℚ) ≤ 1/(T+1:ℚ)+ ∑ j ∈ range T, (if h≤j+1 then step j else 0) := by
  induction T with
  | zero =>
    simp only [Nat.cast_zero,zero_add,div_one,range_zero,sum_empty,add_zero]
    exact (div_le_iff₀ (by exact_mod_cast positive : (0:ℚ)<h)).2 (by rw [one_mul]; exact_mod_cast (show 1≤h by omega))
  | succ T ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases small : h≤T+1
    · rw [if_pos small]
      rw [show (T:ℚ)+1+1=T+2 by ring]
      have drop : step T=1/(T+1:ℚ)-1/(T+2:ℚ) := rfl
      linarith
    · have hl : (T:ℚ)+1+1≤h := by exact_mod_cast (show T+1+1≤h by omega)
      have positiveT : (0:ℚ)<T+1+1 := by positivity
      have positiveh : (0:ℚ)<h := by exact_mod_cast positive
      have nonnegative : 0≤∑ j ∈ range (T+1), (if h≤j+1 then step j else 0) :=
        sum_nonneg (fun j _ => by split <;> simp [step_nonnegative])
      rw [sum_range_succ] at nonnegative
      exact (one_div_le_one_div_of_le positiveT hl).trans (le_add_of_nonneg_right nonnegative)

/-- If at most A·u² labelled primitive lines have a vector of height at most u,
the sum of their reciprocal minima is at most N/(T+1)+A·T; T is any cutoff.
All constants are explicit. -/
theorem reciprocal_minima {ι : Type*} (lines : Finset ι) (height : ι → ℕ)
    (positive : ∀ i ∈ lines,0<height i) (T : ℕ) (A : ℚ)
    (count : ∀ j<T, (((lines.filter (fun i => height i≤j+1)).card:ℕ):ℚ) ≤ A*(j+1:ℚ)^2) :
    ∑ i ∈ lines,1/(height i:ℚ) ≤ (lines.card:ℚ)/(T+1)+A*T := by
  classical
  have localSum (j : ℕ) : ∑ i ∈ lines,(if height i≤j+1 then step j else 0)=
      ((lines.filter (fun i => height i≤j+1)).card:ℚ)*step j := by
    rw [←sum_filter]
    simp
  calc
    _ ≤ ∑ i ∈ lines,(1/(T+1:ℚ)+∑ j ∈ range T,(if height i≤j+1 then step j else 0)) :=
      sum_le_sum (fun i hi => individual _ _ (positive i hi))
    _ = (lines.card:ℚ)/(T+1)+∑ j ∈ range T,((lines.filter (fun i => height i≤j+1)).card:ℚ)*step j := by
      rw [sum_add_distrib,sum_comm (s:=lines) (t:=range T)]
      simp [localSum,div_eq_mul_inv]
    _ ≤ (lines.card:ℚ)/(T+1)+∑ _j ∈ range T,A := by
      apply add_le_add_right
      apply sum_le_sum
      intro j hj
      have h := count j (mem_range.1 hj)
      have hA : 0≤A := by
        by_contra! hneg
        have : A*(j+1:ℚ)^2<0 := mul_neg_of_neg_of_pos hneg (by positivity)
        have : (0:ℚ)≤((lines.filter (fun i => height i≤j+1)).card:ℚ) := by positivity
        linarith
      apply (mul_le_mul_of_nonneg_right h (step_nonnegative j)).trans
      rw [step_eq]
      have d : (0:ℚ)<(j+1:ℚ)*(j+2:ℚ) := by positivity
      rw [mul_one_div,div_le_iff₀ d]
      nlinarith [mul_nonneg hA (show (0:ℚ)≤j+1 by positivity)]
    _ = _ := by simp [mul_comm]
#print axioms reciprocal_minima
end ThreeCubesResearch.HBMTranslatedMinima
