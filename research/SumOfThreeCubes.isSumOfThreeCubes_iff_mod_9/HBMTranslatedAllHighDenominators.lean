import HBMTranslatedDyadicEnergies

/-! The whole high-denominator part of (5.3), in a single bound. All
denominators are included between 2ᵘ and 2ᵛ⁺¹; the lower endpoint may
therefore grow only logarithmically. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAllHighDenominators
open Finset HBMTranslatedHighDenominator HBMTranslatedDyadicEnergies
  HBMTranslatedGridParseval HBMTranslatedFareyCluster HBMTranslatedFrequencyReduction
  HBMTranslatedRationalLargeSieve

theorem high {S u v c N : ℕ} [NeZero S] (uv : u≤v) (cp : 0<c) (np : 0<N)
    (B : ℕ) (T : Finset Row) (valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (region : ∀ w∈T,2^u≤(reduce (frequency c w)).1 ∧ (reduce (frequency c w)).1<2^(v+1))
    (a : Grid S 3→ℂ) :
    (∑ w ∈ T,(w.1.divisors.card:ℝ)/(w.1:ℝ)^2*‖∑ x,a x*phase (frequency c w) x‖^2) ≤
      ((5:ℝ)*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/N*(1+2*Real.pi)^6*∑ x,‖a x‖^2)*
      (128*(S:ℝ)^3/(Real.sqrt 2)^u+(tauMax (2^(v+1)):ℝ)*(288*(2:ℝ)^v*S^2+18432*((2:ℝ)^v)^3)) := by
  classical
  let D (w : Row) := (reduce (frequency c w)).1
  let tag (w : Row) := Nat.log 2 (D w)
  let Z : ℝ := ∑ x,‖a x‖^2
  let A : ℝ := 5*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/N*(1+2*Real.pi)^6*Z
  let F (j : ℕ) : ℝ := (cap (2^j):ℝ)*((S:ℝ)^3/(2:ℝ)^j+144*(2:ℝ)^j*S^2+9216*((2:ℝ)^j)^3)
  have hh := HBMTranslatedReducedWeight.harmonic_nonneg (c*B)
  have ep : 0≤Z := sum_nonneg fun _ _ => sq_nonneg _
  have ap : 0≤A := by dsimp only [A];positivity
  have dp (w) (hw : w∈T) : 0<D w := (Nat.pow_pos (by decide : 0<2)).trans_le (region w hw).1
  have inside (w) (hw : w∈T) : tag w∈Icc u v :=
    mem_Icc.2 ⟨Nat.le_log_of_pow_le (by decide) (region w hw).1,
      Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (dp w hw).ne' (region w hw).2)⟩
  rw [←sum_fiberwise_of_maps_to inside]
  calc
    _ ≤ ∑ j ∈ Icc u v,A*F j := by
      apply sum_le_sum
      intro j _
      let part := T.filter fun w => tag w=j
      have jreg (w) (hw : w∈part) : 2^j≤D w ∧ D w≤2*2^j := by
        obtain ⟨wt,eq⟩ := mem_filter.1 hw
        rw [←eq]
        refine ⟨Nat.pow_log_le_self _ (dp w wt).ne',?_⟩
        have e := (Nat.lt_pow_succ_log_self (by decide : 1<2) (D w)).le
        simpa [tag,pow_succ,Nat.mul_comm] using e
      apply (dyadic (Nat.pow_pos (by decide : 0<2)) cp np B part
        (fun w hw => valid _ (mem_filter.1 hw).1) jreg a).trans_eq
      dsimp only [A,F,Z]
      push_cast
      have nr : (N:ℝ)≠0 := by exact_mod_cast np.ne'
      field_simp [nr]
    _ = A*∑ j ∈ Icc u v,F j := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_sum uv S) ap

#print axioms high
end ThreeCubesResearch.HBMTranslatedAllHighDenominators
