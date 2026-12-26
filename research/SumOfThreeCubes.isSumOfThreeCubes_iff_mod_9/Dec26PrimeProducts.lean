import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Large character bias with distinct moduli. The signs may be zero.
The kth coefficient counts each k-element collection just once. -/
namespace ThreeCubesResearch.PrimeProducts
open Polynomial Finset

variable {ι : Type*}

noncomputable def test (s : Finset ι) (f : ι → ℝ) : ℝ[X] := ∏ i ∈ s, (1+C (f i)*X)

theorem coeff_test (s : Finset ι) (f : ι → ℝ) (k : ℕ) :
    (test s f).coeff k = ∑ t ∈ powersetCard k s, ∏ i ∈ t, f i := by
  classical
  have h : s.powersetCard k = s.powerset.filter (fun t => k=t.card) := by
    ext t
    simp [eq_comm]
  rw [test, prod_one_add, finsetSum_coeff, h, Finset.sum_filter]
  apply sum_congr rfl
  intro t _
  simp [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul,coeff_X_pow]

theorem test_zero (s : Finset ι) (f : ι → ℝ) : (test s f).coeff 0 = 1 := by
  simp [coeff_test]

theorem test_one (s : Finset ι) (f : ι → ℝ) : (test s f).coeff 1 = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [test, coeff_one]
  | @insert i s hi ih =>
    rw [show test (insert i s) f = (1+C (f i)*X)*test s f by simp [test,hi],
      add_mul, one_mul, mul_assoc, coeff_add, ih, coeff_C_mul,
      coeff_X_mul _ 0, test_zero, mul_one, add_comm, sum_insert hi]

theorem differential (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ^ 3 = f i) :
    (1-X^2)*derivative (test s f) =
      (C (∑ i ∈ s, f i) - X*C (∑ i ∈ s, f i ^ 2))*test s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [test]
  | @insert i s hi ih =>
    have h := ih (fun j hj => hf j (mem_insert_of_mem hj))
    have f3 : (C (f i) : ℝ[X])^3 = C (f i) := by rw [← map_pow, hf i (mem_insert_self _ _)]
    rw [show test (insert i s) f = (1+C (f i)*X)*test s f by simp [test,hi],
      sum_insert hi, sum_insert hi, map_add,map_add,map_pow, derivative_mul,
      derivative_add, derivative_one, derivative_C_mul, derivative_X]
    linear_combination (1+C (f i)*X)*h + X^2 * test s f * f3

theorem recurrence (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ^ 3 = f i) (k : ℕ) :
    (k+2:ℝ)*(test s f).coeff (k+2) =
      (∑ i ∈ s, f i)*(test s f).coeff (k+1) -
      ((∑ i ∈ s, f i^2) - (k:ℝ))*(test s f).coeff k := by
  have h := congrArg (fun q : ℝ[X] => q.coeff (k+1)) (differential s f hf)
  have e : (X^2 * derivative (test s f)).coeff (k+1) = (k:ℝ)*(test s f).coeff k := by
    cases k with
    | zero => simp [sq,mul_assoc,coeff_X_mul]
    | succ k =>
      rw [coeff_X_pow_mul _ 2 k, coeff_derivative]
      push_cast; ring
  change ((1-X^2)*derivative (test s f)).coeff (k+1) = _ at h
  rw [sub_mul, one_mul, coeff_sub, e, coeff_derivative, sub_mul,
    mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_C_mul] at h
  push_cast at h
  linear_combination h

/-- The ratio bound for the elementary symmetric recurrence. -/
theorem coefficient_growth {a : ℕ → ℝ} {M N : ℝ} {k : ℕ}
    (a0 : a 0=1) (a1 : a 1=M) (hM : 0<M) (hN : 0≤N)
    (bound : 4*N*(k:ℝ) ≤ M^2)
    (r : ∀ j : ℕ, (j+2:ℝ)*a (j+2)= M*a (j+1)-(N-(j:ℝ))*a j) :
    (M/2)^k ≤ (k.factorial:ℝ)*a k := by
  have step : ∀ j : ℕ, j≤k → 0≤a j ∧ M*a j ≤ 2*(j+1:ℝ)*a (j+1) := by
    intro j hj
    induction j with
    | zero => rw [a0,a1]; norm_num; linarith
    | succ j ih =>
      obtain ⟨hn,hr⟩ := ih (by omega)
      have hp : 0≤a (j+1) :=
        nonneg_of_mul_nonneg_right (le_trans (mul_nonneg hM.le hn) hr) (by positivity)
      have js : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      have jM : 4*N*((j:ℝ)+1) ≤ M^2 :=
        (mul_le_mul_of_nonneg_left js (by positivity)).trans bound
      have e : 2*N*a j ≤ M*a (j+1) := by
        apply le_of_mul_le_mul_left _ (show 0<2*((j:ℝ)+1) by positivity)
        calc
          _ = 4*N*((j:ℝ)+1) * a j := by ring
          _ ≤ M^2*a j := mul_le_mul_of_nonneg_right jM hn
          _ = M*(M*a j) := by ring
          _ ≤ M*(2*(j+1:ℝ)*a (j+1)) := mul_le_mul_of_nonneg_left hr hM.le
          _ = _ := by ring
      refine ⟨hp,?_⟩
      push_cast
      nlinarith only [e, r j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hn]
  have grow : ∀ j : ℕ, j ≤ k → (M/2)^j ≤ (j.factorial:ℝ)*a j := by
    intro j hj
    induction j with
    | zero => simp [a0]
    | succ j ih =>
      have e := (step j (by omega)).2
      rw [pow_succ,Nat.factorial_succ]; push_cast
      calc
        _ ≤ (j.factorial:ℝ)*a j*(M/2) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
        _ = j.factorial / (2:ℝ)*(M*a j) := by ring
        _ ≤ j.factorial / (2:ℝ)*(2*(j+1:ℝ)*a (j+1)) :=
          mul_le_mul_of_nonneg_left e (by positivity)
        _ = _ := by ring
  exact grow k le_rfl

theorem products_lower_pos (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ^ 3 = f i)
    {k : ℕ} (hm : 0 < ∑ i ∈ s, f i)
    (h : 4*(∑ i ∈ s, (f i)^2)*(k:ℝ) ≤ (∑ i ∈ s, f i)^2) :
    ((∑ i ∈ s, f i)/2)^k ≤ (k.factorial:ℝ)*(∑ t ∈ powersetCard k s, ∏ i ∈ t, f i) := by
  rw [← coeff_test]
  exact coefficient_growth (test_zero s f) (test_one s f) hm
    (sum_nonneg fun _ _ => sq_nonneg _) h (recurrence s f hf)

theorem products_lower (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i ^ 3 = f i)
    {k : ℕ} (hm : (∑ i ∈ s, f i) ≠ 0)
    (h : 4*(∑ i ∈ s, (f i)^2)*(k:ℝ) ≤ (∑ i ∈ s, f i)^2) :
    (|∑ i ∈ s, f i|/2)^k ≤ (k.factorial:ℝ)*|∑ t ∈ powersetCard k s, ∏ i ∈ t, f i| := by
  rcases lt_or_gt_of_ne hm with hn|hp
  · rw [abs_of_neg hn]
    have hfn : ∀ i ∈ s, (-f i)^3 = -f i := by
      intro i hi
      rw [neg_pow, hf i hi]; norm_num
    have h' := products_lower_pos s (fun i => -f i) hfn
      (by rw [sum_neg_distrib]; exact neg_pos.mpr hn) (k:=k)
      (by simpa only [neg_sq, sum_neg_distrib] using h)
    rw [sum_neg_distrib] at h'
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have he : (∑ t ∈ powersetCard k s, ∏ i ∈ t, -f i) =
        (-1:ℝ)^k * (∑ t ∈ powersetCard k s, ∏ i ∈ t, f i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [prod_neg, (mem_powersetCard.mp ht).2]
    rw [he]
    refine (le_abs_self _).trans ?_
    simp
  · rw [abs_of_pos hp]
    exact (products_lower_pos s f hf hp h).trans (mul_le_mul_of_nonneg_left
      (le_abs_self _) (by positivity))

end ThreeCubesResearch.PrimeProducts
