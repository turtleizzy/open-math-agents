import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Multiplicity and linear algebra for a simultaneous cubic-residue estimate. -/
namespace ThreeCubesResearch.CubicStep
open Module Polynomial
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/oeis-a389148.lean#L2386-L2396 (via LTS Wiki)
theorem exists_ne_zero_solution_of_finrank_lt
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (h : finrank F W < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨v, hv, hv0⟩ := hk
  exact ⟨v, hv0, hv⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/oeis-a389148.lean#L2065-L2087 (via LTS Wiki)
theorem card_mul_le_natDegree_of_uniform_rootMultiplicity
    {F : Type*} [Field F] (h : F[X]) (hh : h ≠ 0)
    (S : Finset F) {l : ℕ} (hl : 0 < l)
    (hS : ∀ x ∈ S, (X - C x) ^ l ∣ h) :
    l * S.card ≤ h.natDegree := by
  classical
  have hmult : ∀ x ∈ S, l ≤ h.roots.count x := by
    intro x hx
    rw [count_roots]
    exact (le_rootMultiplicity_iff hh).2 (hS x hx)
  have hsubset : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← Multiset.count_pos]
    exact hl.trans_le (hmult x hx)
  calc
    l * S.card = ∑ _x ∈ S, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, h.roots.count x := by
      exact Finset.sum_le_sum fun x hx => hmult x hx
    _ ≤ ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by omega)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := card_roots' h

variable {K : Type*} [Field K]

def op (f P : K[X]) := f*derivative P

private theorem advance {x : K} {f P : K[X]} (hf : f.eval x≠0) {j : ℕ}
    (hj : ((j+1:ℕ):K)≠0)
    (h : (X-C x)^(j+1) ∣ P) (h' : (X-C x)^(j+1) ∣ op f P) :
    (X-C x)^(j+2) ∣ P := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨R,hR⟩ := h'
  unfold op at hR
  rw [hQ,derivative_mul,derivative_pow,derivative_sub,derivative_C,derivative_X,
    sub_zero,Nat.add_sub_cancel] at hR
  have e : f*C ((j+1:ℕ):K)*Q+(X-C x)*(f*derivative Q-R)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero j (X_sub_C_ne_zero x))
    linear_combination hR
  have eh := congrArg (eval x) e
  simp only [eval_add,eval_zero,eval_sub,eval_mul,eval_C,eval_X,sub_self,zero_mul,add_zero] at eh
  have h0 : Q.eval x=0 := (mul_eq_zero.mp eh).resolve_left (mul_ne_zero hf hj)
  obtain ⟨A,hA⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot x from h0)
  exact ⟨A,by rw [hQ,hA,pow_succ _ (j+1),mul_assoc]⟩

theorem op_vanishing {p : ℕ} [Fact p.Prime] {x : ZMod p} {f : (ZMod p)[X]} (hf : f.eval x≠0)
    (l : ℕ) (hl : l≤p) (P : (ZMod p)[X]) (h : ∀ j<l, ((op f)^[j] P).eval x=0) :
    (X-C x)^l ∣ P := by
  induction l generalizing P with
  | zero => simp
  | succ l ih =>
    have h1 := ih (by omega) P (fun j hj => h j (by omega))
    have h2 := ih (by omega) (op f P) (fun j hj => by
      rw [←Function.iterate_succ_apply]
      exact h _ (by omega))
    cases l with
    | zero =>
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (h 0 (by decide))
    | succ j =>
      apply advance hf _ h1 h2
      intro hj
      have hv := Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff _ p _).mp hj)
      omega

#print axioms op_vanishing
end
end ThreeCubesResearch.CubicStep
