import Dec30SieveProduct

/-! Distinct squarefree supports are orthogonal on a full period. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

theorem different (a : Primes S) (b : Primes T) (c : Primes U) (u : T≠U) :
    mean (modulus (S ∪ T ∪ U)) (corr S T U)=0 := by
  rw [corr_mean a b c]
  have r : ∃ p, ¬(p ∈ T ↔ p ∈ U) := by
    by_contra! e
    exact u (Finset.ext e)
  obtain ⟨p,h⟩ := r
  have i : p ∈ S ∪ T ∪ U := by simp; tauto
  let : Fact p.Prime := ⟨((a.union b).union c) p i⟩
  exact Finset.prod_eq_zero i (mismatch S h)

theorem identical (a : Primes S) (b : Primes T) :
    0 ≤ mean (modulus (S ∪ T ∪ T)) (corr S T T) ∧
    mean (modulus (S ∪ T ∪ T)) (corr S T T) ≤ rho S ^ 2 * (3/(modulus T:ℝ)) := by
  have u (p : ℕ) (i : p ∈ S ∪ T ∪ T) :
      0 ≤ mean p (pairWeight S T T p) ∧
      mean p (pairWeight S T T p) ≤ mass S p ^ 2 * (if p ∈ T then price p else 1) := by
    let : Fact p.Prime := ⟨((a.union b).union b) p i⟩
    exact diagonal S T
  rw [corr_mean a b b]
  have i : S ⊆ S ∪ T ∪ T := by intro p h; simp [h]
  have j : T ⊆ S ∪ T ∪ T := by intro p h; simp [h]
  refine ⟨prod_nonneg (fun p r => (u p r).1),?_⟩
  apply (prod_le_prod (fun p r => (u p r).1) (fun p r => (u p r).2)).trans
  unfold mass
  rw [prod_mul_distrib,Finset.prod_pow,pad _ _ i,pad _ _ j]
  exact mul_le_mul_of_nonneg_left (costs T b) (sq_nonneg _)

theorem orthogonal (a : Primes S) (b : Primes T) (c : Primes U) :
    0 ≤ mean (modulus (S ∪ T ∪ U)) (corr S T U) ∧
    mean (modulus (S ∪ T ∪ U)) (corr S T U) ≤
      if T=U then rho S ^ 2 * (3/(modulus T:ℝ)) else 0 := by
  by_cases h : T=U
  · subst U
    rw [if_pos rfl]
    exact identical a b
  rw [different a b c h,if_neg h]
  exact ⟨le_rfl,le_rfl⟩

#print axioms orthogonal

end

end ThreeCubesResearch.Sieve
