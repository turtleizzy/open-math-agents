import DensityPeriodic

namespace SomuTran.Density
open Filter Topology

/-- A union of residue classes has its expected natural density. -/
theorem density_of_residues {W : ℕ} (hW : 0 < W) (A : Finset ℕ) (hA : A ⊆ Finset.range W) :
    Tendsto (fun X : ℕ => (propCount (fun n => n%W∈A) X:ℝ)/X)
      atTop (𝓝 ((A.card:ℝ)/W)) := by
  classical
  let C := Finset.range W \ A
  have hcard : C.card+A.card=W := by simpa [C] using Finset.card_sdiff_add_card_eq_card hA
  have hwr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hsum : (C.card:ℝ)/W + A.card/W = 1 := by
    rw [←add_div,show (C.card:ℝ)+A.card=W by exact_mod_cast hcard,div_self hwr.ne']
  apply tendsto_order.2
  constructor
  · intro b hb
    let e := ((A.card:ℝ)/W-b)/2
    have he : 0 < e := by dsimp [e]; linarith
    have hh := periodic_exception_density (R:=fun n => n%W∈A) (B:=0) hW C
      (fun n _ hn => by
        by_contra hp
        exact hn (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),hp⟩)) he
    filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with X hX hX1
    have hxpos : (0:ℝ)<X := by exact_mod_cast hX1
    have hs : (propCount (fun n => n%W∈A) X:ℝ)/X +
        (propCount (fun n => n%W∉A) X:ℝ)/X=1 := by
      rw [←add_div,show (propCount (fun n => n%W∈A) X:ℝ)+propCount (fun n => n%W∉A) X=X
        by exact_mod_cast propCount_compl (fun n => n%W∈A) X,div_self hxpos.ne']
    dsimp [e] at hX
    linarith
  · intro b hb
    let e := (b-(A.card:ℝ)/W)/2
    have he : 0 < e := by dsimp [e]; linarith
    have hh := periodic_exception_density (R:=fun n => n%W∉A) (B:=0) hW A
      (fun _ _ hn => hn) he
    filter_upwards [hh] with X hX
    simp only [not_not] at hX
    dsimp [e] at hX
    linarith

lemma count_cover (R P D : ℕ → Prop) (h : ∀ n,R n → P n ∨ D n) (X : ℕ) :
    (propCount R X:ℝ)/X ≤ (propCount P X:ℝ)/X+(propCount D X:ℝ)/X := by
  classical
  have hsub : (Finset.range X).filter R ⊆ (Finset.range X).filter P ∪ (Finset.range X).filter D := by
    intro n hn
    obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hn
    obtain hp|hd := h n hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hd⟩)
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [propCount_eq]
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)

/-- Agreement up to a set of density zero preserves the exact density of a
periodic set. The period, numerator, and symmetric difference are explicit. -/
theorem density_of_periodic_with_negligible_errors {R : ℕ → Prop} {W : ℕ} (hW : 0 < W)
    (A : Finset ℕ) (hA : A ⊆ Finset.range W)
    (hD : Tendsto (fun X : ℕ => (propCount (fun n => ¬(R n ↔ n%W∈A)) X:ℝ)/X)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (propCount R X:ℝ)/X) atTop (𝓝 ((A.card:ℝ)/W)) := by
  let P (n : ℕ) := n%W∈A
  let D (n : ℕ) := ¬(R n ↔ P n)
  have hp := density_of_residues hW A hA
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hp.sub hD) (by simpa using hp.add hD)
  · intro X
    have hh := count_cover P R D (fun n hn => by
      by_cases hr : R n
      · exact Or.inl hr
      · exact Or.inr fun he => hr (he.mpr hn)) X
    change (propCount P X:ℝ)/X - (propCount D X:ℝ)/X ≤ (propCount R X:ℝ)/X
    linarith
  · exact count_cover R P D (fun n hn => by
      by_cases h : P n
      · exact Or.inl h
      · exact Or.inr fun he => h (he.mp hn))
end SomuTran.Density

#print axioms SomuTran.Density.density_of_periodic_with_negligible_errors
