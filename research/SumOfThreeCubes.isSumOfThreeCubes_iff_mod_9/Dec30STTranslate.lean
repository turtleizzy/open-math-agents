import Dec30STBin
import Dec30NXStepSum

/-! Two translates with distinct nonzero roots in the power variable satisfy the simple root tests. -/
namespace ThreeCubesResearch.ST

open Polynomial Finset Function NX.Step

set_option maxHeartbeats 1600000

variable {p k d e : ℕ} [hp : Fact p.Prime]

variable {x y r s : ZMod p}

theorem remap (x r : ZMod p) (e : ℕ) :
    (bin x r e).map (emb p)=bin (emb p x) (emb p r) e := by
  simp [bin]

theorem simple_translate (n : 0< e) (q : e< p) (i : x≠0) (j : r≠0) :
    Simple p (bin x r e) := by
  obtain ⟨z,w⟩ := IsAlgClosed.exists_pow_nat_eq (emb p r) n
  refine ⟨z,?_⟩
  rw [remap]
  exact bin_root n q (fun a => i ((emb p).injective (a.trans (map_zero _).symm)))
    (fun a => j ((emb p).injective (a.trans (map_zero _).symm))) w

theorem simple_product (n : 0< e) (q : e< p) (i : x≠0) (l : y≠0)
    (j : r≠0) (v : r≠s) (m : ℕ) : Simple p (bin x r e * bin y s e ^ m) := by
  obtain ⟨z,w⟩ := IsAlgClosed.exists_pow_nat_eq (emb p r) n
  refine ⟨z,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_pow,remap,remap]
  have nz {a : ZMod p} (h : a≠0) : emb p a≠0 :=
    fun i => h ((emb p).injective (i.trans (map_zero _).symm))
  exact bin_pair n q (nz i) (nz l) (nz j) ((emb p).injective.ne v) w m

noncomputable def valid (f g : (ZMod p)[X]) :=
  Finset.univ \ zeros (X*f*g)

theorem valid_card {f g : (ZMod p)[X]} (nf : f≠0) (ng : g≠0)
    (i : f.natDegree≤ e) (j : g.natDegree≤ e) : p ≤ (valid f g).card + 2*e+1 := by
  have h := zeros_bound (mul_ne_zero (mul_ne_zero X_ne_zero nf) ng)
  have t := natDegree_mul_le (p:=X*f) (q:=g)
  have r := natDegree_mul_le (p:=X) (q:=f)
  rw [natDegree_X] at r
  rw [valid,Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,ZMod.card]
  omega

theorem valid_mem {f g : (ZMod p)[X]} (h : x ∈ valid f g) :
    x≠0 ∧ f.eval x≠0 ∧ g.eval x≠0 := by
  simpa [valid,zeros,eval_mul,eval_X,and_assoc] using h

#print axioms simple_translate
#print axioms simple_product
#print axioms valid_card
#print axioms valid_mem

end ThreeCubesResearch.ST
