import DensityClassification

namespace SomuTran.Density.SourceStatement
open Filter Topology
open scoped Classical

/-- The exact density classification with the predicates and counting convention expanded. -/
theorem representation_density_one_iff {s : ℕ} (hs : 4 ≤ s) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n =>
      ∃ p k : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k)).card:ℝ)/X)
        atTop (𝓝 1) ↔ s%12 ≠ 0 ∧ s%12 ≠ 4 :=
  SomuTran.Density.representation_density_one_iff hs

/-- Each of the K indices is natural and has its own positive practical summand. -/
theorem multiplicity_density_one {s : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0) (h4 : s%12 ≠ 4)
    (K : ℕ) :
    Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n =>
      ∃ S : Finset ℕ, K ≤ S.card ∧ ∀ k ∈ S,
        ∃ p : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k)).card:ℝ)/X)
      atTop (𝓝 1) := by
  apply (SomuTran.Density.multiplicity_density_one hs h0 h4 K).congr
  intro X
  congr 2

/-- In each excluded family the lower natural density of the exceptions is at least one sixth. -/
theorem exceptional_lower_density {s : ℕ} (hs : 4 ≤ s) (hb : s%12=0 ∨ s%12=4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1/6-ε ≤ (((Finset.range X).filter (fun n =>
      ¬∃ p k : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+Nat.polygonalNumber s k)).card:ℝ)/X :=
  SomuTran.Density.exceptional_lower_density hs hb hε

end SomuTran.Density.SourceStatement

#print axioms SomuTran.Density.SourceStatement.representation_density_one_iff
#print axioms SomuTran.Density.SourceStatement.multiplicity_density_one
#print axioms SomuTran.Density.SourceStatement.exceptional_lower_density
