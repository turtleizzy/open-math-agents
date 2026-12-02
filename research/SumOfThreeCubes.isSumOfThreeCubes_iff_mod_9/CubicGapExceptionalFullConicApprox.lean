import CubicGapExceptionalConicBase

/-! Weak approximation on a fixed exceptional conic in projectively
invariant real and finite-place windows. Only ordinary nonsingularity,
a rational affine base point and one nonzero local point per window are used. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalFullConicApprox
open CubicGapExceptionalParametrization CubicGapExceptionalConicBase
variable {K ι : Type*} [Field K] [CharZero K] [Finite ι] {L : ι→Type*}
  [∀i, NormedField (L i)] [∀i, CharZero (L i)]

def Unscaled {T : Type*} [Field T] (W : Set (Fin 3→T)) : Prop :=
  ∀X∈W, ∀h : T, h≠0 → (fun j => h*X j)∈W

theorem on_conic (φ : (i : ι)→K→+*L i) (dense : DenseRange (fun x : K => fun i => φ i x))
    (a b d c : K) (n : a*d-b^2≠0) (cn : c≠0) (P : Fin 3→K) (pn : P 2≠0) (on : conic a b d c P=0)
    (U : (i : ι)→Set (Fin 3→L i)) (op : ∀i, IsOpen (U i)) (scale : ∀i, Unscaled (U i))
    (localPoint : ∀i, ∃ Z∈U i, conic (φ i a) (φ i b) (φ i d) (φ i c) Z=0 ∧ ∃j,Z j≠0) :
    ∃ W : Fin 3→K, conic a b d c W=0 ∧ ∀i, φ i ∘ W∈U i := by
  classical
  choose X mem inz nz using localPoint
  let f (i : ι) (Y : Fin 3→L i) := bil (φ i a) (φ i b) (φ i d) (φ i c)
    (project (φ i a) (φ i b) (φ i d) (φ i c) (φ i ∘ P) Y) (X i)
  have hit (i : ι) : ∃Y, f i Y≠0 := by
    apply CubicGapExceptionalConicBase.choose
    · simpa only [←map_pow,←map_mul,←map_sub] using (map_ne_zero (φ i)).mpr n
    · exact (map_ne_zero (φ i)).mpr cn
    · norm_num
    · exact (map_ne_zero (φ i)).mpr pn
    · simpa [conic,map_ofNat] using congrArg (φ i) on
    · exact nz i
  choose Y pass using hit
  let g (i : ι) (Z : Fin 3→(j : ι)→L j) := f i (fun j => Z j i)
  have co (i : ι) : Continuous (g i) := by dsimp [g,f,bil,project,conic]; fun_prop
  have all := isOpen_iInter_of_finite fun i => isOpen_ne_fun (co i) continuous_const (g:=fun _ => 0)
  have near : (fun (j : Fin 3) (i : ι) => Y i j)∈⋂ i, {W | g i W≠0} := Set.mem_iInter.mpr pass
  obtain ⟨V,hV⟩ := (DenseRange.piMap fun _ : Fin 3 => dense).exists_mem_open all ⟨_,near⟩
  let R := project a b d c P V
  have eqn (i : ι) : φ i ∘ R=project (φ i a) (φ i b) (φ i d) (φ i c) (φ i ∘ P) (φ i ∘ V) := by
    funext j; simp [R,project,conic,bil,map_ofNat]
  apply CubicGapExceptionalApproximation.on_conic φ dense a b d c R (project_mem on V) U op
  intro i
  refine ⟨X i,inz i,scale i _ (mem i) _ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) ?_))⟩
  rw [eqn]; exact Set.mem_iInter.mp hV i

#print axioms on_conic
end ThreeCubesResearch.CubicGapExceptionalFullConicApprox
