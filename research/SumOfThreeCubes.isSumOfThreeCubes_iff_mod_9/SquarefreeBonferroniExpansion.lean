import SquarefreeBonferroniModel

/-! Multilinear support expansion over disjoint prime blocks. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

noncomputable def evaluate {α : Type*} [DecidableEq α] (S : Finset α)
    (w : Finset α→ℝ) (f : α→ℝ) := ∑t∈S.powerset,w t*∏p∈t,f p

private theorem recover_left {α : Type*} [DecidableEq α] {S T U V : Finset α}
    (disj : Disjoint S T) (hu : U⊆S) (hv : V⊆T) : (U∪V)∩S=U := by
  ext p;simp only [mem_inter,mem_union]
  exact ⟨fun ⟨either,hs⟩ => either.elim id (fun vv => False.elim (Finset.disjoint_left.mp disj hs (hv vv))),
    fun uu => ⟨Or.inl uu,hu uu⟩⟩

theorem evaluate_disjoint {α : Type*} [DecidableEq α] (S T : Finset α) (disj : Disjoint S T)
    (w v : Finset α→ℝ) (f : α→ℝ) :
    evaluate S w f*evaluate T v f=evaluate (S∪T) (fun t => w (t∩S)*v (t∩T)) f := by
  simp only [evaluate,sum_mul_sum,←sum_product']
  apply sum_bij (fun z _ => z.1∪z.2)
  · rintro ⟨u,v⟩ h; obtain ⟨hu,hv⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hu) (mem_powerset.mp hv))
  · rintro ⟨u,v⟩ h ⟨u',v'⟩ h' eq
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨hu',hv'⟩ := mem_product.mp h'
    change u∪v=u'∪v' at eq
    have a := congrArg (·∩S) eq
    have b := congrArg (·∩T) eq
    rw [recover_left disj (mem_powerset.mp hu) (mem_powerset.mp hv),
      recover_left disj (mem_powerset.mp hu') (mem_powerset.mp hv')] at a
    rw [union_comm u,union_comm u',recover_left disj.symm (mem_powerset.mp hv) (mem_powerset.mp hu),
      recover_left disj.symm (mem_powerset.mp hv') (mem_powerset.mp hu')] at b
    exact Prod.ext a b
  · intro t ht
    refine ⟨(t∩S,t∩T),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩,?_⟩
    change t∩S∪t∩T=t
    rw [←inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp ht)]
  · rintro ⟨u,v'⟩ h;obtain ⟨hu,hv⟩ := mem_product.mp h
    simp only
    rw [recover_left disj (mem_powerset.mp hu) (mem_powerset.mp hv),
      show (u∪v')∩T=v' by rw [union_comm];exact recover_left disj.symm (mem_powerset.mp hv) (mem_powerset.mp hu),
      prod_union (disj.mono (mem_powerset.mp hu) (mem_powerset.mp hv))]
    ring

/-- Finite transfer from a multilinear model to points of a grid, with per-support errors. -/
theorem grid_transfer {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α) (G : Finset β)
    (w : Finset α→ℝ) (f : β→α→ℝ) (g : α→ℝ) (err : Finset α→ℝ)
    (remainder : ∀t∈P.powerset, |(∑z∈G,∏p∈t,f z p)-G.card*(∏p∈t,g p)|≤err t) :
    |(∑z∈G,evaluate P w (f z))-G.card*evaluate P w g|≤∑t∈P.powerset,|w t| * err t := by
  simp only [evaluate]
  rw [sum_comm,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  rw [←mul_sum,show (G.card:ℝ)*(w t*∏p∈t,g p)=w t*(G.card*∏p∈t,g p) by ring,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (remainder t ht) (abs_nonneg _)

#print axioms evaluate_disjoint
#print axioms grid_transfer
end ThreeCubesResearch.SquarefreeBonferroni
