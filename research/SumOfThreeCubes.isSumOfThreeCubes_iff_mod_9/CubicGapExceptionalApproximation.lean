import CubicGapExceptionalParametrization
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.UniformSpace.Completion

/-! Weak approximation for finite parameter windows on the moving cubic
and on one fixed rational conic. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalApproximation
open CubicGapExceptionalContraction CubicGapExceptionalParametrization
open UniformSpace

/-- The diagonal remains dense after completing all the inequivalent places. -/
theorem completed_dense {F ι : Type*} [Field F] [Finite ι] (v : ι→AbsoluteValue F ℝ)
    (nt : ∀ i, (v i).IsNontrivial) (ineq : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
    DenseRange (fun x : F => fun i : ι => ((algebraMap F (WithAbs (v i)) x : WithAbs (v i)) :
      Completion (WithAbs (v i)))) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi nt ineq
  have g := DenseRange.piMap (fun i : ι => (Completion.denseRange_coe (α:=WithAbs (v i))))
  exact g.comp h (by apply continuous_pi; intro i; exact Continuous.comp (Completion.continuous_coe (α:=WithAbs (v i))) (continuous_apply i))

section Approx
variable {F ι : Type*} [CommRing F] [Finite ι] {L : ι→Type*}
  [∀ i, CommRing (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalRing (L i)]
variable (φ : (i : ι)→F→+*L i) (dense : DenseRange (fun x : F => fun i => φ i x))

include dense in
private theorem choose_vector {m : ℕ} (U : (i : ι)→Set (Fin m→L i))
    (op : ∀ i, IsOpen (U i)) (hit : ∀ i, (U i).Nonempty) :
    ∃ X : Fin m→F, ∀ i, φ i ∘ X ∈ U i := by
  choose Y hy using hit
  let g := fun (i : ι) (x : Fin m→(i : ι)→L i) => fun j => x j i
  have cont (i) : Continuous (g i) := by
    apply continuous_pi; intro j; exact (continuous_apply i).comp (continuous_apply j)
  have all := isOpen_iInter_of_finite fun i => (op i).preimage (cont i)
  have mem : (fun (j : Fin m) (i : ι) => Y i j)∈⋂ i, (g i) ⁻¹' U i := Set.mem_iInter.mpr hy
  obtain ⟨X,good⟩ := (DenseRange.piMap fun _ : Fin m => dense).exists_mem_open all ⟨_,mem⟩
  exact ⟨X,Set.mem_iInter.mp good⟩

private theorem conic_map (f : F→+*L i) (A B D c : F) (P X : Fin 3→F) :
    f ∘ project A B D c P X=project (f A) (f B) (f D) (f c) (f ∘ P) (f ∘ X) := by
  funext j; simp [project,conic,bil,map_ofNat]
private theorem move_map (f : F→+*L i) (a b c d k : F) (X : Fin 4→F) :
    f ∘ retr a b c d k X=retr (f a) (f b) (f c) (f d) (f k) (f ∘ X) := by
  funext j; fin_cases j <;> simp [retr,move,exceptional,level,polar,invol,map_ofNat]

include dense

/-- Open projective local windows on a conic with a global point can be met
simultaneously by one global point. The local bilinear tests exclude precisely
the tangent line of the global base point. -/
theorem on_conic (A B D c : F) (P : Fin 3→F) (on : conic A B D c P=0)
    (U : (i : ι)→Set (Fin 3→L i)) (op : ∀ i, IsOpen (U i))
    (places : ∀ i, ∃ X : Fin 3→L i, conic (φ i A) (φ i B) (φ i D) (φ i c) X=0 ∧
      (fun j => -(2*bil (φ i A) (φ i B) (φ i D) (φ i c) (φ i ∘ P) X)*X j)∈U i) :
    ∃ Z : Fin 3→F, conic A B D c Z=0 ∧ ∀ i, φ i ∘ Z∈U i := by
  let f i := project (φ i A) (φ i B) (φ i D) (φ i c) (φ i ∘ P)
  have hit (i) : ((f i) ⁻¹' U i).Nonempty := by
    obtain ⟨X,h,mem⟩ := places i
    exact ⟨X,by change f i X∈U i; simpa only [f,project_recovered _ h] using mem⟩
  obtain ⟨X,hX⟩ := choose_vector φ dense _ (fun i => (op i).preimage (continuous_project ..)) hit
  exact ⟨project A B D c P X,project_mem on X,fun i => by rw [conic_map]; exact hX i⟩

/-- Open local windows on the rational locus of the exceptional cubic can
also be met simultaneously without first supplying a global point. -/
theorem on_moving [IsDomain F] (a b c d k : F) (kn : k≠0)
    (U : (i : ι)→Set (Fin 4→L i)) (op : ∀ i, IsOpen (U i))
    (places : ∀ i, ∃ X : Fin 4→L i, move (φ i a) (φ i b) (φ i c) (φ i d) (φ i k) X=0 ∧
      (fun j => move (φ i a) (φ i b) (φ i c) (φ i d) (φ i k) (invol (φ i k) X)*X j)∈U i) :
    ∃ Z : Fin 4→F, move a b c d k Z=0 ∧ ∀ i, φ i ∘ Z∈U i := by
  let f i := retr (φ i a) (φ i b) (φ i c) (φ i d) (φ i k)
  have hit (i) : ((f i) ⁻¹' U i).Nonempty := by
    obtain ⟨X,h,mem⟩ := places i
    exact ⟨X,by change f i X∈U i; simpa only [f,retrieved h] using mem⟩
  obtain ⟨X,hX⟩ := choose_vector φ dense _ (fun i => (op i).preimage (continuous_retr ..)) hit
  exact ⟨retr a b c d k X,parametrizes kn X,fun i => by rw [move_map]; exact hX i⟩
end Approx

#print axioms completed_dense
#print axioms on_conic
#print axioms on_moving
end ThreeCubesResearch.CubicGapExceptionalApproximation
