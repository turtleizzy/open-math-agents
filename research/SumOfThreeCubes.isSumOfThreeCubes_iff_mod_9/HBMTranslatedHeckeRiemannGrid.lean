import HBMTranslatedHeckeRiemannCells

/-! An explicit three-dimensional Riemann sum, uniform in arbitrary
sample positions in the unit lattice cells and in the lattice spacing. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRiemannGrid
open MeasureTheory Set Finset HBMTranslatedPrimitiveTriples HBMTranslatedHeckeCompactLattice
  HBMTranslatedHeckeRiemannCells
open scoped Classical NNReal

theorem finite_grid (U : Finset Vec) (node : Vec→Space) (inside : ∀ z∈U,node z∈cell z)
    (F : Space→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F) {h : ℝ} (hp : 0<h)
    (cover : ∀ x : Space,F (h • x)≠0 → ∃ z∈U,x∈cell z) :
    ‖(∑ z∈U,F (h • node z))-((h^3)⁻¹:ℝ) • (∫ x,F x)‖≤U.card*((L:ℝ)*h) := by
  let G (x : Space) := F (h • x)
  have cont : Continuous G := lip.continuous.comp (by fun_prop : Continuous (fun x : Space => h • x))
  have add := integral_biUnion_finset U (fun z _ => measurable z)
    (fun z _ w _ hz => HBMTranslatedHeckeRiemannCells.disjoint hz) (fun z _ => integral_cell G cont z)
  have total : (∫ x in ⋃ z∈U,cell z,G x)=∫ x,G x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx;by_contra ne
    obtain ⟨z,hz,into⟩:=cover x ne
    exact hx (mem_iUnion.2 ⟨z,mem_iUnion.2 ⟨hz,into⟩⟩)
  have quot : (∫ x,G x)=((h^3)⁻¹:ℝ) • (∫ x,F x) := by
    rw [show (∫ x,G x)=(∫ x : Space,F (h • x)) from rfl,Measure.integral_comp_smul_of_nonneg volume F h (hR:=hp.le)]
    simp
  rw [←quot,←total,add,←sum_sub_distrib]
  calc
    _ ≤ ∑ z∈U,‖F (h • node z)-∫ x in cell z,G x‖ := norm_sum_le _ _
    _ ≤ ∑ _z∈U,(L:ℝ)*h := sum_le_sum (fun z hz => quadrature F lip hp.le z _ (inside z hz))
    _ = _ := by simp

theorem cover (m : ℕ) (x : Space) (bound : ∀ i,|x i| ≤ m) : ∃ z∈centers m,x∈cell z := by
  let z : Vec:=fun i => ⌊x i⌋
  have memz : z∈centers m := by
    apply Fintype.mem_piFinset.2;intro i
    obtain ⟨l,r⟩:=abs_le.1 (bound i)
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast;exact l),Int.floor_le_iff.2 (by push_cast;linarith)⟩
  exact ⟨z,memz,HBMTranslatedHeckeRiemannCells.mem.2 (fun i => ⟨Int.floor_le _,Int.lt_floor_add_one _⟩)⟩

theorem compact_grid (m : ℕ) (node : Vec→Space) (inside : ∀ z,node z∈cell z)
    (F : Space→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F) {h : ℝ} (hp : 0<h)
    (support : ∀ x : Space,F (h • x)≠0 → ∀ i,|x i| ≤ m) :
    ‖(∑ z∈centers m,F (h • node z))-((h^3)⁻¹:ℝ) • (∫ x,F x)‖≤(2*m+1:ℕ)^3*((L:ℝ)*h) := by
  simpa only [card_centers,Nat.cast_pow] using
    finite_grid (centers m) node (fun z _ => inside z) F lip hp (fun x nx => cover m x (support x nx))

#print axioms finite_grid
#print axioms compact_grid
end ThreeCubesResearch.HBMTranslatedHeckeRiemannGrid
