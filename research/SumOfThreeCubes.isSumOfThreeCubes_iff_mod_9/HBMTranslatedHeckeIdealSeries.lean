import HBMTranslatedHeckeSmoothExhaust
import HBMTranslatedHeckePositivity

/-! Euler's identity for sums over nonzero integral ideals of arbitrary
number fields, including omitted factors encoded by zero. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeIdealSeries
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckeSmoothIdeals HBMTranslatedHeckeSmoothExhaust
  Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem truncated (w : NZ K→*ℂ) (S : Finset (PrimeIdeals K)) (m : ℕ) :
    (∏ P∈S,∑ j∈range m,(w P.val)^j)=∑ I∈HBMTranslatedHeckeSmoothExhaust.box S m,w I := by
  rw [←prod_attach S (fun P : PrimeIdeals K => ∑ j∈range m,(w P.val)^j),←univ_eq_attach,
    prod_univ_sum,HBMTranslatedHeckeSmoothExhaust.box,sum_image (smooth_inj _ Subtype.val_injective).injOn]
  apply sum_congr rfl
  intro e _
  rw [smooth,map_prod]
  simp only [map_pow]

theorem euler_ideals (w : NZ K→*ℂ) (sum : Summable w)
    (small : ∀ P : PrimeIdeals K,‖w P.val‖<1) :
    HasProd (fun P : PrimeIdeals K => (1-w P.val)⁻¹) (∑' I,w I) := by
  change Tendsto (fun S : Finset (PrimeIdeals K) => ∏ P∈S,(1-w P.val)⁻¹) atTop _
  apply Metric.tendsto_atTop.2
  intro ε ep
  have sums : Tendsto (fun W : Finset (NZ K) => ∑ I∈W,w I) atTop (𝓝 (∑' I,w I)) := sum.hasSum
  obtain ⟨W,hW⟩ := Metric.tendsto_atTop.1 sums (ε/2) (by linarith)
  obtain ⟨P,n,exhaust⟩ := cofinal W
  refine ⟨P,?_⟩
  intro S sub
  have cv := tendsto_finsetProd (s:=S) (fun p _ => (hasSum_geometric_of_norm_lt_one (small p)).tendsto_sum_nat)
  refine lt_of_le_of_lt (le_of_tendsto (cv.dist tendsto_const_nhds) ?_) (show ε/2<ε by linarith)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [truncated]
  exact (hW _ (exhaust S sub m hm)).le

#print axioms euler_ideals
end ThreeCubesResearch.HBMTranslatedHeckeIdealSeries
