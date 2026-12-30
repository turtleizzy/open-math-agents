import Dec29ICNOctantBoundary

/-! A union of stars with distinct leaves, up to finite exceptions, cannot
support a locally finite one-chain having a single odd vertex. -/
namespace ThreeCubesResearch.ICN.Octant.Data

open Finset
variable {I V E T : Type} [DecidableEq V] [DecidableEq E] [DecidableEq T]
  {D : Data I V E T}

def core (D : Data I V E T) := insert D.root (D.exc.biUnion D.ends)
def edges (D : Data I V E T) := D.exc ∪ (D.core.biUnion D.stars)
def nodes (D : Data I V E T) := insert D.root (D.edges.biUnion D.ends)

omit [DecidableEq E] in
theorem leaf_in_core (R : D.Rules) {e : E}
    (ne : D.C e ≠ 0) (tan : D.tangent e) : D.leaf e ∈ D.core := by
  by_contra out
  have nr : D.leaf e ≠ D.root := by
    intro h
    exact out (mem_insert.mpr (Or.inl h))
  have step := odd R (D.leaf e)
  rw [if_neg nr] at step
  have inc := R.leaf_mem e tan
  have rest (f : E) (_ : f ∈ D.stars (D.leaf e)) (h : f ≠ e) :
      D.up f (D.leaf e) * D.C f = 0 := by
    by_cases a : D.up f (D.leaf e) = 0
    · exact mul_eq_zero_of_left a _
    by_cases b : D.C f = 0
    · exact mul_eq_zero_of_right _ b
    have m : f ∉ D.exc := by
      intro hf
      exact out (mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨f,hf,R.end_mem _ _ a⟩)))
    exact False.elim (h (R.unique e f tan (tangent_of_active R b m) a))
  rw [sum_eq_single_of_mem e (star_mem R inc ne) rest] at step
  exact mul_ne_zero inc ne step

theorem support (R : D.Rules) {e : E} (ne : D.C e ≠ 0) : e ∈ D.edges := by
  by_cases h : e ∈ D.exc
  · exact mem_union.mpr (Or.inl h)
  have tan := tangent_of_active R ne h
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr
    ⟨D.leaf e,leaf_in_core R ne tan,star_mem R (R.leaf_mem _ tan) ne⟩))

theorem global_odd (R : D.Rules) (v : V) :
    ∑ e ∈ D.edges, D.up e v * D.C e = if v = D.root then 1 else 0 := by
  rw [←odd R v]
  trans ∑ e ∈ D.edges ∪ D.stars v, D.up e v * D.C e
  · apply sum_subset subset_union_left
    intro e _ h
    have z : D.C e = 0 := by_contra (fun p => h (support R p))
    rw [z,mul_zero]
  · symm
    apply sum_subset subset_union_right
    intro e _ h
    by_cases t : D.up e v = 0
    · rw [t,zero_mul]
    have z : D.C e = 0 := by_contra (fun p => h (star_mem R t p))
    rw [z,mul_zero]

theorem impossible (R : D.Rules) : False := by
  have aug (e : E) (he : e ∈ D.edges) : ∑ v ∈ D.nodes, D.up e v = 0 := by
    rw [←R.aug e]
    symm
    apply sum_subset
    · intro v h
      exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨e,he,h⟩))
    · intro v _ h
      exact by_contra (fun p => h (R.end_mem e v p))
  have zero : ∑ v ∈ D.nodes, ∑ e ∈ D.edges, D.up e v * D.C e = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro e he
    rw [←sum_mul,aug e he,zero_mul]
  simp only [global_odd R,sum_ite_eq'] at zero
  have hr : D.root ∈ D.nodes := mem_insert_self _ _
  rw [if_pos hr] at zero
  exact one_ne_zero zero

#print axioms support
#print axioms impossible

end ThreeCubesResearch.ICN.Octant.Data
