import Mathlib

/-! The inverse of the split chart has uniformly bounded fibres. -/
namespace ThreeCubesResearch.ICN.Reciprocal
open Polynomial

theorem split_ratio {n u r p l K : ℚ}
    (hu : u ≠ 0) (hr : r ≠ 0) (hp : p ≠ 0)
    (h₁ : n-u^3+r^3 = -3*l*u^2*r)
    (h₂ : p*((n-u^3-2*r^3)^2+9*n*r^3) = -9*n*u^2*r^2)
    (h₃ : p*K = -n) :
    n = u^3-r^3-3*l*u^2*r ∧ K = l^2*u^2-l*r^2+u*r := by
  have hn : n = u^3-r^3-3*l*u^2*r := by linear_combination h₁
  refine ⟨hn,?_⟩
  apply mul_left_cancel₀ (show 9*p*u^2*r^2 ≠ 0 by positivity)
  rw [hn] at h₂ h₃
  linear_combination 9*u^2*r^2*h₃-h₂

noncomputable def fiberPolynomial (n K l : ℚ) : ℚ[X] :=
  C (K^3)*(X^3 - C (3*l)*X^2 - 1)^2 - C (n^2)*(C (l^2)*X^2 + X - C l)^3

theorem fiber_nonzero (n K l : ℚ) (hn : n ≠ 0) (hl : l ≠ 0) :
    fiberPolynomial n K l ≠ 0 := by
  intro he
  have h := congrArg (fun p : ℚ[X] => (derivative p).eval 0) he
  simp [fiberPolynomial,derivative_mul,derivative_pow] at h
  aesop

theorem fiber_degree (n K l : ℚ) : (fiberPolynomial n K l).natDegree ≤ 6 := by
  unfold fiberPolynomial
  compute_degree

theorem fiber_root {n K l u r : ℚ} (hr : r ≠ 0)
    (hn : n = u^3-r^3-3*l*u^2*r) (hK : K = l^2*u^2-l*r^2+u*r) :
    (fiberPolynomial n K l).eval (u/r) = 0 := by
  simp only [fiberPolynomial,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_one]
  rw [hn,hK]
  field_simp
  ring

theorem fiber_bound {n K l : ℚ} (hn : n ≠ 0) (hl : l ≠ 0) :
    ∃ S : Finset ℚ, S.card ≤ 6 ∧ ∀ u r : ℚ, r ≠ 0 →
      n = u^3-r^3-3*l*u^2*r → K = l^2*u^2-l*r^2+u*r → u/r ∈ S := by
  let f := fiberPolynomial n K l
  refine ⟨f.roots.toFinset,?_,?_⟩
  · exact le_trans (Multiset.toFinset_card_le f.roots)
      (le_trans (Polynomial.card_roots' f) (fiber_degree n K l))
  intro u r hr h₁ h₂
  exact Multiset.mem_toFinset.mpr
    ((mem_roots (fiber_nonzero n K l hn hl)).mpr (fiber_root hr h₁ h₂))

#print axioms split_ratio
#print axioms fiber_nonzero
#print axioms fiber_degree
#print axioms fiber_root
#print axioms fiber_bound
end ThreeCubesResearch.ICN.Reciprocal
