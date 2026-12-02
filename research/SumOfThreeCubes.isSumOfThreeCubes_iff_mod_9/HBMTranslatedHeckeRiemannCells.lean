import HBMTranslatedHeckeCompactLattice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Unit lattice cells in cubic coordinates and their quantitative
complex-valued Lipschitz quadrature error. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRiemannCells
open MeasureTheory Set Finset HBMTranslatedPrimitiveTriples
open scoped Classical NNReal
abbrev Space := Fin 3→ℝ

def cell (z : Vec) : Set Space := Set.pi Set.univ (fun i => Ico (z i:ℝ) (z i+1))

theorem mem {z : Vec} {x : Space} : x∈cell z ↔ ∀ i,(z i:ℝ)≤x i ∧ x i<z i+1 := by simp [cell,Set.mem_pi]
theorem measurable (z : Vec) : MeasurableSet (cell z) := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
theorem volume_cell (z : Vec) : volume (cell z)=1 := by simp [cell,Real.volume_pi_Ico]
theorem diameter {z : Vec} {x y : Space} (hx : x∈cell z) (hy : y∈cell z) : dist x y≤1 := by
  apply (dist_pi_le_iff zero_le_one).2
  intro i;rw [Real.dist_eq,abs_le]
  obtain ⟨a,b⟩:=mem.1 hx i
  obtain ⟨c,d⟩:=mem.1 hy i
  constructor <;> linarith

theorem integral_cell (F : Space→ℂ) (fc : Continuous F) (z : Vec) : IntegrableOn F (cell z) := by
  let a : Space:=fun i => z i
  let b : Space:=fun i => z i+1
  exact (fc.continuousOn.integrableOn_compact (isCompact_Icc (a:=a) (b:=b))).mono_set
    (fun x h => ⟨fun i => (mem.1 h i).1,fun i => (mem.1 h i).2.le⟩)

theorem quadrature (F : Space→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F) {h : ℝ} (hp : 0≤h)
    (z : Vec) (y : Space) (hy : y∈cell z) :
    ‖F (h • y)-(∫ x in cell z,F (h • x))‖≤(L:ℝ)*h := by
  let G (x : Space) := F (h • x)
  have cont : Continuous G := lip.continuous.comp (by fun_prop : Continuous (fun x : Space => h • x))
  have vc := volume_cell z
  have vr : volume.real (cell z)=1 := by simp [Measure.real,vc]
  have fs : volume (cell z)<⊤ := by rw [vc];simp
  have integ := integral_cell G cont z
  have const_int : IntegrableOn (fun _ : Space => G y) (cell z) := integrableOn_const fs.ne
  have eq : G y-∫ x in cell z,G x=∫ x in cell z,G y-G x := by
    rw [MeasureTheory.integral_sub const_int integ,setIntegral_const,vr,one_smul]
  change ‖G y-∫ x in cell z,G x‖≤_
  rw [eq]
  have bound (x : Space) (hx : x∈cell z) : ‖G y-G x‖≤(L:ℝ)*h := by
    rw [←dist_eq_norm]
    apply (lip.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg hp]
    exact mul_le_of_le_one_right hp (diameter hy hx)
  simpa [vr] using norm_setIntegral_le_of_norm_le_const fs bound

theorem disjoint {z w : Vec} (zw : z≠w) : Disjoint (cell z) (cell w) := by
  apply Set.disjoint_left.2
  intro x hz hw;apply zw
  funext i
  obtain ⟨a,b⟩:=mem.1 hz i
  obtain ⟨c,d⟩:=mem.1 hw i
  have e : (z i:ℝ)<w i+1 := a.trans_lt d
  have f : (w i:ℝ)<z i+1 := c.trans_lt b
  have ei : z i<w i+1 := by exact_mod_cast e
  have fi : w i<z i+1 := by exact_mod_cast f
  omega

#print axioms quadrature
#print axioms disjoint
end ThreeCubesResearch.HBMTranslatedHeckeRiemannCells
