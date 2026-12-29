import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A product form of the polynomial abc estimate, without a coprimality hypothesis. -/
namespace ThreeCubesResearch.ICN.Hall.Barrier
open Polynomial

abbrev P := ℚ[X]

private theorem ddeg (f : P) : (X * derivative f).natDegree ≤ f.natDegree := by
  by_cases h : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h,derivative_C,mul_zero,natDegree_zero]
    exact Nat.zero_le _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X]
  have := natDegree_derivative_lt h
  omega

private theorem dcoeff (f : P) :
    (X * derivative f).coeff f.natDegree = f.leadingCoeff * (f.natDegree : ℚ) := by
  cases h : f.natDegree with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul,coeff_derivative,←h,coeff_natDegree,h]
    push_cast
    ring

private theorem independent (f g : P) (hf : f ≠ 0) (hg : g ≠ 0)
    (lt : g.natDegree < f.natDegree) :
    derivative f * g - f * derivative g ≠ 0 := by
  intro h
  have e : (X * derivative f) * g = f * (X * derivative g) := by
    linear_combination X*h
  have ee := congrArg (fun q : P => q.coeff (f.natDegree+g.natDegree)) e
  rw [coeff_mul_add_eq_of_natDegree_le (ddeg f) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (ddeg g),
    dcoeff, dcoeff, coeff_natDegree, coeff_natDegree] at ee
  have nz : f.leadingCoeff * g.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg)
  have eq : (f.natDegree : ℚ) = (g.natDegree : ℚ) := by
    apply mul_left_cancel₀ nz
    linear_combination ee
  have : f.natDegree = g.natDegree := by exact_mod_cast eq
  omega

theorem product_bound (f z d : P) (hf : f ≠ 0) (hz : z ≠ 0)
    (lt : z.natDegree < f.natDegree) (div : d ∣ derivative f * z - f * derivative z) :
    d.natDegree + 1 ≤ f.natDegree + z.natDegree := by
  have hi := natDegree_le_of_dvd div (independent f z hf hz lt)
  have df := natDegree_derivative_lt (show f.natDegree ≠ 0 by omega)
  have m := natDegree_mul_le (p:=derivative f) (q:=z)
  by_cases h : z.natDegree = 0
  · have hu : derivative z = 0 := by rw [eq_C_of_natDegree_eq_zero h,derivative_C]
    rw [hu,mul_zero,sub_zero] at hi
    omega
  have u := natDegree_sub_le (derivative f * z) (f * derivative z)
  have v := natDegree_mul_le (p:=f) (q:=derivative z)
  have dz := natDegree_derivative_lt h
  omega

#print axioms product_bound
end ThreeCubesResearch.ICN.Hall.Barrier
