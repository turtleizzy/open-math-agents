import DensityRational
import DensityExtraObstruction
import DensityQuantitativeStatement

namespace SomuTran.Density.SourceStatement
open Filter Topology
open scoped Classical

/-- A finite set of K witnesses is equivalent to the exact count of all ordinary indices. -/
theorem many_iff_count {s : ℕ} (hs : 4 ≤ s) (K n : ℕ) :
    ManyRepresentations s K n ↔ K ≤ representationCount s n := by
  classical
  rw [representationCount_eq hs]
  have he (k : ℕ) : k∈practicalIndices s n ↔
      ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k := by
    simp only [practicalIndices,Finset.mem_filter,Finset.mem_range,ordinary_eq_polygonalNumber hs]
    constructor
    · rintro ⟨_,hp,hpr⟩
      exact ⟨n-Nat.polygonalNumber s k,hp,hpr,by omega⟩
    · rintro ⟨p,hp,hpr,hh⟩
      have hk : k ≤ Nat.polygonalNumber s k := by unfold Nat.polygonalNumber; omega
      exact ⟨by omega,by omega,by rwa [show n-Nat.polygonalNumber s k=p by omega]⟩
  constructor
  · rintro ⟨S,hS,hrep⟩
    exact hS.trans (Finset.card_le_card fun k hk => (he k).2 (hrep k hk))
  · intro h
    exact ⟨_,h,fun k hk => (he k).1 hk⟩

/-- For each order at least five the algorithm gives the same density for
every positive target number of distinct representations. -/
theorem rational_density {s K : ℕ} (hs : 5 ≤ s) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => K ≤ representationCount s n)).card:ℝ)/X)
      atTop (𝓝 ((densityFraction s).1/((densityFraction s).2:ℝ))) := by
  have he := funext (fun n => propext (many_iff_count (by omega : 4 ≤ s) K n))
  simpa only [he,propCount_eq] using multiplicity_density_rational hs hK

/-- Characterization of the orders with limiting density five sixths. -/
theorem density_five_sixths_iff {s K : ℕ} (hs : 4 ≤ s) (hK : 1 ≤ K) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => K ≤ representationCount s n)).card:ℝ)/X)
      atTop (𝓝 (5/6)) ↔ (s%12=0 ∨ s%12=4) ∧ (5 ∣ s-2 ∨ 7 ∣ s-2) := by
  have he := funext (fun n => propext (many_iff_count hs K n))
  simpa only [he,propCount_eq] using Excluded.multiplicity_density_five_sixths_iff hs hK

end SomuTran.Density.SourceStatement
#print axioms SomuTran.Density.SourceStatement.rational_density
#print axioms SomuTran.Density.SourceStatement.density_five_sixths_iff
