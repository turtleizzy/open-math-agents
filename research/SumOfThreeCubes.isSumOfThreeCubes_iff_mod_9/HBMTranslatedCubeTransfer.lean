import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Transfer of a level crossing in a source cube to its lattice vertex.
It holds on every fixed compact subset of a smooth chart and is uniform
in the target level. Coordinates in R^n carry their sup norm. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedCubeTransfer
open Metric Set Filter
open scoped Topology Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]

theorem neighborhood (K O : Set E) (hk : IsCompact K) (ho : IsOpen O) (sub : K⊆O)
    (F : E→ℝ) (smooth : ∀ x∈O,ContDiffAt ℝ 1 F x) :
    ∃ L δ : ℝ,0≤L ∧ 0<δ ∧ ∀ x∈K,∀ y,dist y x≤δ → y∈O ∧ |F y-F x|≤L*dist y x := by
  obtain ⟨r,rp,ropen⟩ := hk.exists_cthickening_subset_open ho sub
  obtain ⟨s,sp,compact⟩ := hk.exists_isCompact_cthickening
  let δ := min r s
  let C := cthickening δ K
  have into : C⊆O := (cthickening_mono (min_le_left ..) K).trans ropen
  have compactC : IsCompact C := compact.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right ..) K)
  have localLip : LocallyLipschitzOn C F := by
    intro x hx
    obtain ⟨B,U,hU,bnd⟩ := (smooth x (into hx)).exists_lipschitzOnWith
    exact ⟨B,U,nhdsWithin_le_nhds hU,bnd⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compactC localLip
  refine ⟨L,δ,L.coe_nonneg,lt_min rp sp,?_⟩
  intro x hx y near
  have hy : y∈C := mem_cthickening_of_dist_le y x δ K hx near
  exact ⟨into hy,by simpa only [Real.dist_eq] using hL.dist_le_mul y hy x (self_subset_cthickening K hx)⟩

/-- A point v where the level set meets a unit cube and an integer corner w
are at most 1 apart in the sup metric. After scaling, a cubic obtains an
O(T²) error and a translated-log expression obtains an O(1/T) error. -/
theorem crossing (K O : Set E) (hk : IsCompact K) (ho : IsOpen O) (sub : K⊆O)
    (F : E→ℝ) (smooth : ∀ x∈O,ContDiffAt ℝ 1 F x) :
    ∃ L δ : ℝ,0≤L ∧ 0<δ ∧ ∀ {T s t z H : ℝ} (v w : E),0<T → 0≤s → 1/T≤δ →
    T⁻¹ • v∈K → dist w v≤1 → (∀ u∈O,F (T • u)=s*F u+t) → |F v-z|≤H →
    T⁻¹ • w∈O ∧ |F w-z|≤H+L*s/T := by
  obtain ⟨L,δ,lp,dp,lips⟩ := neighborhood K O hk ho sub F smooth
  refine ⟨L,δ,lp,dp,?_⟩
  intro T s t z H v w tp sp small inz step scaling close
  have dr : dist (T⁻¹ • w) (T⁻¹ • v)≤1/T := by
    rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.2 tp.le),one_div]
    exact (mul_le_mul_of_nonneg_left step (inv_nonneg.2 tp.le)).trans_eq (mul_one _)
  obtain ⟨inside,gap⟩ := lips _ inz _ (dr.trans small)
  refine ⟨inside,?_⟩
  have eq (x : E) (hx : T⁻¹ • x∈O) : F x=s*F (T⁻¹ • x)+t := by
    have h := scaling (T⁻¹ • x) hx
    rwa [smul_smul,mul_inv_cancel₀ tp.ne',one_smul] at h
  have shift : |F w-F v|≤L*s/T := by
    rw [eq w inside,eq v (sub inz),add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg sp]
    have g := gap.trans (mul_le_mul_of_nonneg_left dr lp)
    exact (mul_le_mul_of_nonneg_left g sp).trans_eq (by ring)
  have tri := dist_triangle (F w) (F v) z
  simp only [Real.dist_eq] at tri
  linarith

#print axioms crossing
end ThreeCubesResearch.HBMTranslatedCubeTransfer
