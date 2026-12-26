import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-! The local inverse square root used in the finite Ramanujan model.
The proof only uses finite sums. -/

namespace ThreeCubesResearch.InverseSquare
open Finset ArithmeticFunction

noncomputable def coeff (i : ℕ) : ℝ := Nat.centralBinom i / (4:ℝ)^i

@[simp] lemma coeff_zero : coeff 0 = 1 := by simp [coeff]

lemma coeff_bound (i : ℕ) : 0 ≤ coeff i ∧ coeff i ≤ 1 := by
  unfold coeff
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast Nat.centralBinom_le_four_pow i

lemma coeff_succ (i : ℕ) :
    2 * (i+1:ℕ) * coeff (i+1) = (2*(i:ℝ)+1) * coeff i := by
  have h : (↑(i+1:ℕ):ℝ) * Nat.centralBinom (i+1) =
      2*(2*(i:ℝ)+1) * Nat.centralBinom i := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  unfold coeff
  rw [pow_succ]
  field_simp
  linear_combination 2*h

private lemma weight (n : ℕ) :
    (n:ℝ) * (∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2) =
       ∑ p ∈ antidiagonal n, 2 * (p.1:ℝ) * coeff p.1 * coeff p.2 := by
  have h := Finset.Nat.sum_antidiagonal_swap (n := n)
    (f := fun p => (p.1:ℝ) * coeff p.1 * coeff p.2)
  change (∑ p ∈ antidiagonal n, (p.2:ℝ) * coeff p.2 * coeff p.1) = _ at h
  rw [Finset.mul_sum]
  calc
    _ = ∑ p ∈ antidiagonal n, ((p.1:ℝ)*coeff p.1*coeff p.2 +
        (p.2:ℝ)*coeff p.2*coeff p.1) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      rw [← Finset.mem_antidiagonal.mp hp, Nat.cast_add]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring

theorem coeff_square (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (↑(n+1:ℕ):ℝ) ≠ 0 by positivity)
    rw [weight, Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    calc
      _ = ∑ p ∈ antidiagonal n, (2*(p.1:ℝ)*coeff p.1*coeff p.2 +
          coeff p.1*coeff p.2) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [coeff_succ]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← weight, ih]; push_cast; ring

noncomputable def term (a : ℝ) (i : ℕ) : ℝ := coeff i * (-a)^i

lemma term_bound (a : ℝ) (i : ℕ) : |term a i| ≤ |a|^i := by
  rw [term, abs_mul, abs_pow, abs_neg, abs_of_nonneg (coeff_bound i).1]
  exact mul_le_of_le_one_left (by positivity) (coeff_bound i).2

theorem term_square (a : ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, term a p.1 * term a p.2 = (-a)^n := by
  calc
    _ = (∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2) * (-a)^n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro p hp
      rw [← Finset.mem_antidiagonal.mp hp, pow_add]
      unfold term
      ring
    _ = _ := by rw [coeff_square, one_mul]

#print axioms coeff_square
#print axioms term_square

end ThreeCubesResearch.InverseSquare
