import HBMTranslatedHighDenominator
import HBMTranslatedDivisorBound

/-! A power-saving range for the completed Type II energy. For a grid of side
H⁸ and every H²≤Q≤H⁶, the rational-frequency loss after the dyadic q⁻¹
weight is bounded by an explicit multiple of H⁻¹ times the grid volume. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHighRangeSaving
open Finset HBMTranslatedFareyCluster HBMTranslatedRationalLargeSieve
  HBMTranslatedGridParseval HBMTranslatedFrequencyReduction HBMTranslatedHighDenominator

def threshold := (8^8:ℕ)^(2^8)

theorem cap_le {Q H : ℕ} (qp : 0<Q) (large : 2*threshold≤H^2) (qh : Q≤H^6) :
    cap Q≤H := by
  apply Finset.sup_le
  intro q hq
  obtain ⟨lo,hi⟩ := mem_Icc.1 hq
  apply (Nat.pow_le_pow_iff_left (by decide : (8:ℕ)≠0)).1
  calc
    q.divisors.card^8≤threshold*q := HBMTranslatedDivisorBound.tau_pow (qp.trans_le lo).ne' (by decide)
    _ ≤ threshold*(2*H^6) := Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left 2 qh))
    _ = (2*threshold)*H^6 := by ring
    _ ≤ H^2*H^6 := Nat.mul_le_mul_right _ large
    _ = H^8 := by ring

theorem polynomial_saving {S Q H : ℕ} (hp : 0<H) (lo : H^2≤Q) (hi : Q*H^2≤S) :
    H^2*(S^3+144*Q^2*S^2+9216*Q^4) ≤9361*Q*S^3 := by
  have one : 1≤H^2 := Nat.pow_pos hp
  have qs : Q≤S := (show Q≤Q*H^2 by simpa only [Nat.mul_one] using Nat.mul_le_mul_left Q one).trans hi
  have a : H^2*S^3≤Q*S^3 := Nat.mul_le_mul_right _ lo
  have b : H^2*Q^2*S^2≤Q*S^3 := calc
    _ = Q*S^2*(Q*H^2) := by ring
    _ ≤ Q*S^2*S := Nat.mul_le_mul_left _ hi
    _ = _ := by ring
  have d : H^2*Q^4≤Q*S^3 := calc
    _ = Q*(Q^2*(Q*H^2)) := by ring
    _ ≤ Q*(S^2*S) := Nat.mul_le_mul_left Q (Nat.mul_le_mul (Nat.pow_le_pow_left qs 2) hi)
    _ = _ := by ring
  nlinarith only [a,b,d]

theorem saving {S Q c N H : ℕ} [NeZero S] (hp : 0<H) (cp : 0<c) (np : 0<N)
    (large : 2*threshold≤H^2) (low : H^2≤Q) (high : Q≤H^6) (side : Q*H^2≤S)
    (B : ℕ) (T : Finset Row) (valid : ∀ w∈T,N<w.1 ∧ w.1≤B ∧ ∀ i,w.2 i<c*w.1)
    (region : ∀ w∈T,Q≤(reduce (frequency c w)).1 ∧ (reduce (frequency c w)).1≤2*Q)
    (a : Grid S 3→ℂ) :
    (∑ w ∈ T,(w.1.divisors.card:ℝ)/(w.1:ℝ)^2*‖∑ x,a x*phase (frequency c w) x‖^2) ≤
      (46805*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)/(N*H))*
      ((1+2*Real.pi)^6*(S:ℝ)^3*∑ x,‖a x‖^2) := by
  have qp := (Nat.pow_pos hp (n:=2)).trans_le low
  apply (dyadic qp cp np B T valid region a).trans
  let F : ℝ := (S:ℝ)^3+144*Q^2*S^2+9216*Q^4
  let C : ℝ := 5*c*(HBMTranslatedReducedWeight.harmonic (c*B)+1)*(1+2*Real.pi)^6
  let E : ℝ := ∑ x,‖a x‖^2
  have qr : (0:ℝ)<Q := by exact_mod_cast qp
  have hr : (0:ℝ)<H := by exact_mod_cast hp
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have capr : (cap Q:ℝ)≤H := by exact_mod_cast cap_le qp large high
  have poly : (H:ℝ)^2*F ≤9361*Q*(S:ℝ)^3 := by
    dsimp only [F]; exact_mod_cast polynomial_saving hp low side
  have ge : 0≤E := sum_nonneg fun _ _ => sq_nonneg _
  have hn := HBMTranslatedReducedWeight.harmonic_nonneg (c*B)
  have gc : 0≤C := by dsimp only [C]; positivity
  have gf : 0≤F := by dsimp only [F]; positivity
  have saving : (cap Q:ℝ)*F/Q ≤9361*(S:ℝ)^3/H := by
    rw [div_le_div_iff₀ qr hr]
    calc
      _ ≤ ((H:ℝ)*F)*H := by gcongr
      _ = (H:ℝ)^2*F := by ring
      _ ≤ _ := poly.trans_eq (by ring)
  calc
    _ = (C/N*E)*((cap Q:ℝ)*F/Q) := by dsimp only [C,E,F];ring
    _ ≤ (C/N*E)*(9361*(S:ℝ)^3/H) := mul_le_mul_of_nonneg_left saving (mul_nonneg (div_nonneg gc nr.le) ge)
    _ = _ := by dsimp only [C,E];ring

#print axioms saving
end ThreeCubesResearch.HBMTranslatedHighRangeSaving
