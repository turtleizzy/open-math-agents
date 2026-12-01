import SelbergMass
import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A kernel-checked sufficient condition for the ordinary-progression subgoal of
the proposed fork reduction of the catalogue's Goldbach step. All zero-location and corrected progression
estimates are visible hypotheses. -/
namespace GoldbachConductor

open Finset

def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

theorem conductor_weight_at_cutoff {n : ℕ} (hn : 1000000 < n) (he : Even n) (r : ℕ) :
    conductorWeight n (cutoff n) r * (2*r : ℕ) ≤ (Real.log n)^2 := by
  let D := cutoff n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0<n)
  have hL : 13 ≤ Real.log (n : ℝ) := by
    have h : (2:ℝ)^19 ≤ n := by norm_num; exact_mod_cast (by omega : 524288 ≤ n)
    have hlog := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith [Real.log_two_gt_d9]
  have hDsq : D^2 ≤ n :=
    (Nat.sqrt_le' _).trans (Nat.div_le_self _ _)
  have hD : Real.log D ≤ Real.log n / 2 := by
    by_cases hz : D=0
    · simp [hz]; linarith
    have h := Real.log_le_log (by positivity : 0 < (D:ℝ)^2) (show (D:ℝ)^2 ≤ n by exact_mod_cast hDsq)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have h2 : 1 + Real.log ((2*D:ℕ):ℝ) ≤ 0.64 * Real.log n := by
    by_cases hz : D=0
    · simp [hz]; linarith
    push_cast
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hz)]
    linarith [Real.log_two_lt_d9]
  have hlog := conductor_weight_log_bound (D := D) (r := r) he
  have hmul := mul_le_mul hD h2 (by linarith [Real.log_natCast_nonneg (2*D)]) (by linarith)
  have hh := mul_le_mul (Real.exp_one_lt_three.le) hmul
    (mul_nonneg (Real.log_natCast_nonneg D) (by linarith [Real.log_natCast_nonneg (2*D)])) (by norm_num)
  change conductorWeight n D r * (2*r : ℕ) ≤ _
  calc
    _ ≤ _ := hlog
    _ ≤ (Real.log n)^2 := by nlinarith [sq_nonneg (Real.log (n:ℝ))]

private lemma sq_le_exp {y : ℝ} (hy : 0 ≤ y) : y^2 ≤ Real.exp y := by
  have h1 := Real.add_one_le_exp (y/2-1)
  have ht : y ≤ Real.exp (y/2) := by
    calc
      y ≤ 2*Real.exp (y/2-1) := by linarith
      _ ≤ Real.exp 1 * Real.exp (y/2-1) :=
        mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (y/2)^2 := pow_le_pow_left₀ hy ht _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

lemma conductor_weight_nonneg (n D r : ℕ) : 0 ≤ conductorWeight n D r := by
  unfold conductorWeight
  apply sum_nonneg
  intro d hd
  exact div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)) (by positivity)

/-- A single real zero with (1-β)√r at least 6 costs at most n/36. -/
theorem exceptional_power_budget {n r : ℕ} {β : ℝ} (hn : 1000000 < n) (he : Even n)
    (hhalf : 1/2 ≤ β) (hβ : β ≤ 1) (hgap : 36 ≤ (1-β)^2 * r) :
    conductorWeight n (cutoff n) r * ((n:ℝ)^β / β) ≤ n / 36 := by
  let W := conductorWeight n (cutoff n) r
  let L := Real.log (n:ℝ)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hW : 0 ≤ W := conductor_weight_nonneg _ _ _
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hh : W * (2*(r:ℝ)) ≤ L^2 := by
    simpa [W,L] using conductor_weight_at_cutoff hn he r
  have hexp := sq_le_exp (mul_nonneg (sub_nonneg.mpr hβ) hL)
  have h72 : W*72 ≤ Real.exp ((1-β)*L) := calc
    _ ≤ ((1-β)^2*r)*(2*W) := by nlinarith [mul_le_mul_of_nonneg_right hgap (by linarith : 0≤2*W)]
    _ = (1-β)^2 * (W*(2*r)) := by ring
    _ ≤ (1-β)^2 * L^2 := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ ≤ _ := by simpa [mul_pow] using hexp
  have hident : Real.exp ((1-β)*L) * (n:ℝ)^β = n := by
    rw [Real.rpow_def_of_pos hnR, ← Real.exp_add, show (1-β)*L + Real.log n*β = L by dsimp [L]; ring,
      Real.exp_log hnR]
  have hp := mul_le_mul_of_nonneg_right h72 (Real.rpow_nonneg hnR.le β)
  rw [hident] at hp
  change W * (_/β) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0<β)]
  nlinarith [mul_le_mul_of_nonneg_left hhalf hnR.le]

noncomputable def discrepancy (n d : ℕ) : ℝ :=
  (∑ p ∈ (range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.ModEq d p n), Real.log (p : ℝ)) -
    n / (d.totient : ℝ)

noncomputable def correctedError (n r : ℕ) (b : ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d *
      |discrepancy n d + (if r ∣ d then b / d.totient else 0)|

lemma remove_correction (n r : ℕ) (b : ℝ) :
    correctedError n r 0 ≤ correctedError n r b + conductorWeight n (cutoff n) r * |b| := by
  let s := (Icc 1 (cutoff n)).filter (fun d => d.Coprime n)
  let w := fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ)| * Real.log d
  let c := fun d : ℕ => if r ∣ d then b/d.totient else 0
  have hsub : (Icc 1 (cutoff n)).filter (fun d => d.Coprime n ∧ r ∣ d) = s.filter (r ∣ ·) := by
    ext d
    simp [s, and_assoc]
  have hsum : (∑ d ∈ s, w d * |c d|) = conductorWeight n (cutoff n) r * |b| := by
    unfold conductorWeight
    rw [hsub, sum_mul]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases h : r ∣ d
    · simp only [c,h,if_true,abs_div,abs_of_nonneg (show 0 ≤ (d.totient:ℝ) by positivity)]
      dsimp [w]; ring
    · simp [c,h]
  unfold correctedError
  simp only [zero_div, ite_self, add_zero]
  change (∑ d ∈ s, w d * |discrepancy n d|) ≤ (∑ d ∈ s, w d * |discrepancy n d + c d|) + _
  rw [← hsum, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _))
  calc
    _ = |(discrepancy n d + c d) - c d| := by ring_nf
    _ ≤ _ := abs_sub _ _

/-- The conclusion is the exact ordinary-progression H2 from the proposed fork reduction. The
corrected estimate and the zero gap are assumptions supplied by analytic work. -/
theorem standard_H2_of_corrected
    (h : ∀ n : ℕ, 1000000 < n → Even n → ∃ (r : ℕ) (β b : ℝ),
      1/2 ≤ β ∧ β ≤ 1 ∧ 36 ≤ (1-β)^2*r ∧ |b| ≤ (n:ℝ)^β/β ∧
      correctedError n r b ≤ (24/125-1/36 : ℝ)*n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro n hn he
  obtain ⟨r,β,b,hhalf,hβ,hgap,hb,herr⟩ := h n hn he
  have hW := conductor_weight_nonneg n (cutoff n) r
  have hc := (mul_le_mul_of_nonneg_left hb hW).trans (exceptional_power_budget hn he hhalf hβ hgap)
  have hh := remove_correction n r b
  have hz : correctedError n r 0 ≤ 24/125*n := by linarith
  simpa [correctedError, discrepancy, cutoff] using hz

#print axioms GoldbachConductor.exceptional_power_budget
#print axioms GoldbachConductor.standard_H2_of_corrected

end GoldbachConductor
