import HBMTranslatedIdealMoment
import HBMTranslatedHighRangeSaving

/-! Mean-square norm of actual ideal-divisor-bounded coefficients on a grid,
including a user-specified finite multiplicity of representatives per ideal. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealCoefficients
open Finset HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedIdealMoment
  HBMTranslatedFareyCluster HBMTranslatedFrequencyReduction HBMTranslatedRationalLargeSieve
  HBMTranslatedGridParseval HBMTranslatedHighDenominator HBMTranslatedHighRangeSaving
variable (K : Type*) [Field K] [NumberField K]

theorem coefficients {A : Type*} [Fintype A] (C : ℝ) (V R : ℕ) (L : ℝ) (_lp : 0≤L)
    (moment : (∑ I ∈ below K V,((divs K I).card:ℝ)^2)≤C*V*((Nat.log 2 V:ℝ)+1)^3)
    (a : A→ℂ) (ideal : A→NZ K) (size : ∀ x,a x≠0 → norm K (ideal x)≤V)
    (weight : ∀ x,a x≠0 → ‖a x‖≤L*(divs K (ideal x)).card)
    (copies : ∀ I ∈ below K V,(univ.filter fun x => a x≠0 ∧ ideal x=I).card≤R) :
    (∑ x,‖a x‖^2) ≤ (R:ℝ)*L^2*(C*V*((Nat.log 2 V:ℝ)+1)^3) := by
  classical
  let T := univ.filter fun x => a x≠0
  have into (x) (hx : x∈T) : ideal x∈below K V := (mem_below _).2 (size x (mem_filter.1 hx).2)
  have decomp : (∑ x,‖a x‖^2)=∑ x ∈ T,‖a x‖^2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases e : a x=0 <;> simp [e]
  rw [decomp,←sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ I ∈ below K V,(R:ℝ)*L^2*((divs K I).card:ℝ)^2 := by
      apply sum_le_sum
      intro I hi
      let sub := T.filter fun x => ideal x=I
      have n : sub.card≤R := by simpa only [sub,T,filter_filter] using copies I hi
      calc
        _ ≤ ∑ _x ∈ sub,(L*((divs K I).card:ℝ))^2 := by
          apply sum_le_sum
          intro x hx
          obtain ⟨ht,eq⟩ := mem_filter.1 hx
          exact pow_le_pow_left₀ (norm_nonneg _) (eq ▸ weight x (mem_filter.1 ht).2) 2
        _ = (sub.card:ℝ)*(L*((divs K I).card:ℝ))^2 := by simp
        _ ≤ R*(L*((divs K I).card:ℝ))^2 := by gcongr
        _ = _ := by ring
    _ = (R:ℝ)*L^2*∑ I ∈ below K V,((divs K I).card:ℝ)^2 := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left moment (by positivity)

theorem ideal_saving :
    ∃ C : ℝ,0≤C ∧ ∀ {S Q c N H : ℕ} [NeZero S] (_hp : 0<H) (_cp : 0<c) (_np : 0<N)
    (_large : 2*threshold≤H^2) (_low : H^2≤Q) (_high : Q≤H^6) (_side : Q*H^2≤S)
    (B : ℕ) (T : Finset Row) (_valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (_region : ∀ w∈T,Q≤(reduce (frequency c w)).1 ∧ (reduce (frequency c w)).1≤2*Q)
    (V R : ℕ) (L : ℝ) (_lp : 0≤L) (a : Grid S 3→ℂ) (ideal : Grid S 3→NZ K)
    (_size : ∀ x,a x≠0 → norm K (ideal x)≤V)
    (_weight : ∀ x,a x≠0 → ‖a x‖≤L*(divs K (ideal x)).card)
    (_copies : ∀ I ∈ below K V,(univ.filter fun x => a x≠0 ∧ ideal x=I).card≤R),
    (∑ w ∈ T,(w.1.divisors.card:ℝ)/(w.1:ℝ)^2*‖∑ x,a x*phase (frequency c w) x‖^2) ≤
      (46805*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/(N*H))*
      ((1+2*Real.pi)^6*(S:ℝ)^3*((R:ℝ)*L^2*(C*V*((Nat.log 2 V:ℝ)+1)^3))) := by
  obtain ⟨C,cn,m⟩ := second_moment K
  refine ⟨C,cn,?_⟩
  intro S Q c N H inst hp cp np large low high side B T va region V R L lp a it sz wt copies
  apply (saving hp cp np large low high side B T va region a).trans
  have hn := HBMTranslatedReducedWeight.harmonic_nonneg (c*B)
  have h := coefficients K C V R L lp (m V) a it sz wt copies
  gcongr
#print axioms ideal_saving
end ThreeCubesResearch.HBMTranslatedIdealCoefficients
