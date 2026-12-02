import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fin.Basic

/-! Excluding the small denominator values while preserving an arithmetic progression. -/
namespace ThreeCubesResearch.PrescribedSplice
open Polynomial

theorem avoid_on_AP (F : ℤ[X]) (hF : F≠0) (t a : ℤ) (ha : a≠0) :
    ∃ k : ℤ, F.eval (t+k*a)≠0 := by
  classical
  have inj : Function.Injective (fun k : ℤ => t+k*a) :=
    fun _ _ e => mul_right_cancel₀ ha (add_left_cancel e)
  obtain ⟨k,hk⟩ := (F.roots.toFinset.finite_toSet.preimage inj.injOn).exists_notMem
  exact ⟨k,fun z => hk (Multiset.mem_toFinset.2 ((mem_roots hF).2 z))⟩

theorem avoid_shape (F : Fin 4 → ℤ[X]) (t d c : ℤ) (hd : d≠0)
    (h0 : (F 0).eval 0≠0)
    (h01 : ((F 0).eval 0)^2≠((F 1).eval 0)^2)
    (h02 : ((F 0).eval 0)^2≠((F 2).eval 0)^2)
    (h12 : ((F 1).eval 0)^2≠((F 2).eval 0)^2)
    (hD : (F 3).eval 0≠(F 3).eval 1) :
    ∃ k : ℤ, let x := t+k*d
      (F 0).eval x≠0 ∧ ((F 0).eval x)^2≠((F 1).eval x)^2 ∧
      ((F 0).eval x)^2≠((F 2).eval x)^2 ∧ ((F 1).eval x)^2≠((F 2).eval x)^2 ∧
      (F 3).eval x≠0 ∧ (F 3).eval x≠c ∧ (F 3).eval x≠ -c := by
  let N := F 0*(F 0^2-F 1^2)*(F 0^2-F 2^2)*(F 1^2-F 2^2)
  have nz : N≠0 := by
    intro e
    have h := congrArg (eval (0:ℤ)) e
    simpa [N,sub_ne_zero, h0,sub_ne_zero.mpr h01,sub_ne_zero.mpr h02,sub_ne_zero.mpr h12] using h
  have nc (z : ℤ) : F 3-C z≠0 := by
    intro hz
    exact hD (by simp [sub_eq_zero.mp hz])
  have nD : F 3≠0 := by simpa using nc 0
  obtain ⟨k,hk⟩ := avoid_on_AP (N*F 3*(F 3-C c)*(F 3-C (-c)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero nz nD) (nc c)) (nc _)) t d hd
  use k
  simpa [N,ne_eq,not_or,sub_eq_zero,add_eq_zero_iff_eq_neg, and_assoc] using hk

#print axioms avoid_shape
end ThreeCubesResearch.PrescribedSplice
