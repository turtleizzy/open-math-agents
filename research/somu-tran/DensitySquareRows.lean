import DensityPeriodicApprox
import DensitySeedRows

namespace SomuTran.Density
open Filter Topology

/-- A member of this finite union has a seed congruence and a nonzero square
root modulo the associated prime. -/
def squareSeeded (P : Finset ℕ) (n : ℕ) : Prop :=
  ∃ ℓ∈P, Good 4 n ℓ ∧ n%seedPeriod ℓ∈seedRows 4 ℓ

def squareSeedPeriod (P : Finset ℕ) : ℕ := ∏ ℓ∈P,(max 1 ℓ)*seedPeriod ℓ

noncomputable def squareSeedRows (P : Finset ℕ) : Finset ℕ := by
  classical exact (Finset.range (squareSeedPeriod P)).filter (squareSeeded P)

noncomputable def squareSeedFraction (P : Finset ℕ) : ℝ :=
  (squareSeedRows P).card/(squareSeedPeriod P:ℝ)

lemma squareSeedPeriod_pos (P : Finset ℕ) : 0 < squareSeedPeriod P :=
  Finset.prod_pos fun ℓ _ => Nat.mul_pos (by omega) (seedPeriod_pos ℓ)

lemma squareSeedRows_subset (P : Finset ℕ) : squareSeedRows P ⊆ Finset.range (squareSeedPeriod P) := by
  classical exact Finset.filter_subset ..

lemma squareSeedFraction_le_one (P : Finset ℕ) : squareSeedFraction P ≤ 1 := by
  have hc := Finset.card_le_card (squareSeedRows_subset P)
  rw [Finset.card_range] at hc
  exact (div_le_one (by exact_mod_cast squareSeedPeriod_pos P)).2 (by exact_mod_cast hc)

lemma squareSeed_periodic (P : Finset ℕ) (n : ℕ) :
    squareSeeded P n ↔ n%squareSeedPeriod P ∈ squareSeedRows P := by
  classical
  rw [squareSeedRows,Finset.mem_filter,Finset.mem_range]
  simp only [Nat.mod_lt _ (squareSeedPeriod_pos P),true_and,squareSeeded]
  apply exists_congr
  intro ℓ
  by_cases hm : ℓ∈P
  · have hd : (max 1 ℓ)*seedPeriod ℓ ∣ squareSeedPeriod P := Finset.dvd_prod_of_mem _ hm
    have hper := (dvd_mul_left (seedPeriod ℓ) (max 1 ℓ)).trans hd
    rw [Nat.mod_mod_of_dvd _ hper]
    by_cases hpos : 0<ℓ
    · have hl : ℓ ∣ squareSeedPeriod P := by
        rw [max_eq_right hpos] at hd
        exact (dvd_mul_right ℓ (seedPeriod ℓ)).trans hd
      rw [good_periodic hl]
    · have hz : ℓ=0 := by omega
      simp [hz,Good]
  · simp [hm]


lemma squareSeeded_density (P : Finset ℕ) :
    Tendsto (fun X : ℕ => (propCount (squareSeeded P) X:ℝ)/X) atTop (𝓝 (squareSeedFraction P)) := by
  have he := funext fun n => propext (squareSeed_periodic P n)
  rw [he]
  exact density_of_residues (squareSeedPeriod_pos P) (squareSeedRows P) (squareSeedRows_subset P)

/-- The supremum of the explicitly finite periodic lower approximations. -/
noncomputable def squareDensity : ℝ := sSup (Set.range squareSeedFraction)

lemma squareSeedFraction_le (P : Finset ℕ) : squareSeedFraction P ≤ squareDensity :=
  le_csSup ⟨1,by rintro _ ⟨Q,rfl⟩;exact squareSeedFraction_le_one Q⟩ ⟨P,rfl⟩

end SomuTran.Density
#print axioms SomuTran.Density.squareSeeded_density
