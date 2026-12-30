import Dec30NXStepAux

/-! Counting points with any prescribed nonzero quadratic character using the auxiliary polynomial. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {a b p k t d : ℕ} [CharP F p]

theorem total (f : F[X]) (s : Finset F) :
    ∑ x ∈ s, rootMultiplicity x f ≤ f.natDegree := by
  classical
  simp_rw [← Polynomial.count_roots]
  let M := s ∪ f.roots.toFinset
  have u : s ⊆ M := Finset.subset_union_left
  have i : ∀ x ∈ f.roots, x ∈ M := fun x e =>
    Finset.mem_union_right _ (Multiset.mem_toFinset.mpr e)
  exact (Finset.sum_le_sum_of_subset u).trans
    ((Multiset.sum_count_eq_card i).le.trans f.card_roots')

theorem count (u : 2*k+1=p) (v : 2*a+d<p) (r : t*(a+b+t*d+1)<2*a*b) (q : t≤p)
    (hp : p.Prime) (f : F[X]) (w : f.natDegree≤d) (z : F) (j : Odd (rootMultiplicity z f))
    (ε : F) (s : Finset F)
    (e : ∀ x ∈ s, x^p=x ∧ (f.eval x)^k=ε ∧ f.eval x≠0) :
    s.card * t ≤ a+p*b+k*d := by
  obtain ⟨c,h,g⟩ := kernel f k ε w r
  have n := aux_ne u (by omega : 2*a+f.natDegree<p) z j h
  have l : s.card*t ≤ ∑ x ∈ s, rootMultiplicity x (aux p k f c) := by
    rw [show s.card*t=∑ _x ∈ s, t by simp]
    apply Finset.sum_le_sum
    intro x i
    by_cases wt : t=0
    · simp [wt]
    have b' : t-1 < rootMultiplicity x (aux p k f c) := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors n
      · intro m y
        obtain ⟨a₀,a₁,a₂⟩ := e x i
        exact aux_root f c a₀ a₁ a₂ (g m (by omega))
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne,CharP.cast_eq_zero_iff F p,hp.dvd_factorial]
      omega
    omega
  exact l.trans ((total _ _).trans ((aux_bound _ _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _)))

#print axioms count

end Step

end ThreeCubesResearch.NX
