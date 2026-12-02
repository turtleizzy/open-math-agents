import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

/-! Height control for integral parameters of a fixed nonzero polynomial. -/
namespace ThreeCubesResearch.PolynomialValueSize
open Polynomial Finset

theorem degree_bound (F : ℤ[X]) (nz : F≠0) :
    ∃ K : ℕ, ∀ v : ℤ, v.natAbs^F.natDegree≤K+2*(F.eval v).natAbs := by
  classical
  let S := {x : ℤ | |F.eval x|≤|F.eraseLead.eval x|}
  have fs : S.Finite := finite_abs_eval_le_of_degree_lt (degree_eraseLead_lt nz)
  let T := fs.toFinset
  let K := ∑ v ∈T, v.natAbs^F.natDegree
  refine ⟨K,fun v => ?_⟩
  by_cases mem : v∈S
  · have bound := single_le_sum (f:=fun w : ℤ => w.natAbs^F.natDegree)
      (fun _ _ => Nat.zero_le _) (fs.mem_toFinset.mpr mem)
    exact bound.trans (Nat.le_add_right K _)
  · change ¬|F.eval v|≤|F.eraseLead.eval v| at mem
    have tops := congrArg (eval v) (eraseLead_add_C_mul_X_pow F)
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at tops
    have lc : (1:ℤ)≤|F.leadingCoeff| := by
      have pos := abs_pos.mpr (leadingCoeff_ne_zero.mpr nz);omega
    have top : |v|^F.natDegree≤|F.leadingCoeff*v^F.natDegree| := by
      rw [abs_mul,abs_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right lc (pow_nonneg (abs_nonneg v) _)
    have tri := abs_sub (F.eval v) (F.eraseLead.eval v)
    rw [←show F.leadingCoeff*v^F.natDegree=F.eval v-F.eraseLead.eval v by linarith only [tops]] at tri
    have small : |v|^F.natDegree≤2*|F.eval v| := by linarith only [top,tri,lt_of_not_ge mem]
    have ints : ((v.natAbs^F.natDegree:ℕ):ℤ)≤((2*(F.eval v).natAbs:ℕ):ℤ) := by
      simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs] using small
    exact (show v.natAbs^F.natDegree≤2*(F.eval v).natAbs by exact_mod_cast ints).trans
      (Nat.le_add_left ..)

#print axioms degree_bound
end ThreeCubesResearch.PolynomialValueSize
