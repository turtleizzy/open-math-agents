import ExceptionalBudget

/-! Direct control of a family of progression errors in the exact ordinary
Goldbach subgoal. No distribution estimate or Dirichlet-zero hypothesis is used. -/
namespace GoldbachConductor
open Finset

private lemma log_ge_one {n : ℕ} (hn : 1000000 < n) : 1 ≤ Real.log n := by
  rw [← Real.exp_le_exp, Real.exp_log (show (0:ℝ)<n by exact_mod_cast (by omega : 0<n))]
  exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3≤n))

lemma progression_discrepancy_bound {n d : ℕ} (hn : 1000000 < n) (he : Even n) (hd : 0<d) :
    |discrepancy n d| ≤ ((n : ℝ)/d.totient)*Real.log n := by
  classical
  let s := (range (n+1)).filter (fun p => p.Prime ∧ Nat.ModEq d p n)
  have hm {p : ℕ} (hp : p ∈ s) : p ≤ n ∧ p.Prime ∧ Nat.ModEq d p n := by
    obtain ⟨hr,hp,ha⟩ := mem_filter.mp hp
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hr),hp,ha⟩
  have hcard : s.card ≤ n/d := by
    rw [← Nat.card_multiples']
    apply card_le_card_of_injOn (fun p => n-p)
    · intro p hp
      obtain ⟨hpn,hpp,hpeq⟩ := hm hp
      have hpne : p≠n := by
        rintro rfl
        have := hpp.even_iff.mp he
        omega
      change n-p ∈ (range n.succ).filter (fun k => k ≠ 0 ∧ d ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, (Nat.modEq_iff_dvd' hpn).mp hpeq⟩
    · intro p hp q hq h
      have hpn := (hm hp).1
      have hqn := (hm hq).1
      change n-p = n-q at h
      omega
  have hphi : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hcardR : (s.card:ℝ) ≤ (n:ℝ)/d.totient := by
    apply (le_div_iff₀ hphi).mpr
    exact_mod_cast (Nat.mul_le_mul hcard (Nat.totient_le d)).trans (Nat.div_mul_le_self n d)
  have hsum : (∑ p ∈ s, Real.log p) ≤ (n:ℝ)/d.totient * Real.log n := calc
    _ ≤ ∑ _p ∈ s, Real.log (n:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact Real.log_le_log (by exact_mod_cast (hm hp).2.1.pos) (by exact_mod_cast (hm hp).1)
    _ = (s.card:ℝ)*Real.log n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (Real.log_natCast_nonneg _)
  have hplus : (n:ℝ)/d.totient ≤ (n:ℝ)/d.totient * Real.log n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (log_ge_one hn)
      (by positivity : (0:ℝ) ≤ n/d.totient)
  change |(∑ p ∈ s, Real.log p) - (n:ℝ)/d.totient| ≤ _
  have hsn : 0 ≤ ∑ p ∈ s, Real.log p := sum_nonneg (by intros; exact Real.log_natCast_nonneg _)
  have ha : (0:ℝ) ≤ n/d.totient := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The full, uncorrected error on the original moduli divisible by r. -/
noncomputable def multipleError (n r : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n ∧ r ∣ d),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |discrepancy n d|

theorem multiple_error_scaled {n : ℕ} (hn : 1000000 < n) (he : Even n) (r : ℕ) :
    multipleError n r * (2*r : ℕ) ≤ (n:ℝ)*(Real.log n)^3 := by
  have hsum : multipleError n r ≤ conductorWeight n (cutoff n) r * ((n:ℝ)*Real.log n) := by
    unfold multipleError conductorWeight
    rw [sum_mul]
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have h := mul_le_mul_of_nonneg_left (progression_discrepancy_bound hn he hd0)
      (mul_nonneg (abs_nonneg (ArithmeticFunction.moebius d : ℝ)) (Real.log_natCast_nonneg d))
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have hw := conductor_weight_at_cutoff hn he r
  calc
    _ ≤ (conductorWeight n (cutoff n) r *((n:ℝ)*Real.log n))*(2*r : ℕ) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (conductorWeight n (cutoff n) r *(2*r : ℕ))*((n:ℝ)*Real.log n) := by ring
    _ ≤ (Real.log n)^2*((n:ℝ)*Real.log n) :=
      mul_le_mul_of_nonneg_right hw (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
    _ = _ := by ring

theorem large_conductor_tail {n r : ℕ} (hn : 1000000 < n) (he : Even n)
    (hr : 10*(Real.log n)^3 ≤ r) : multipleError n r ≤ n / 20 := by
  have hnn := log_ge_one hn
  have hL : 0 < (Real.log n)^3 := by positivity
  have hE : 0 ≤ multipleError n r := by
    unfold multipleError
    exact sum_nonneg (by intros; exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)) (abs_nonneg _))
  have hscaled := multiple_error_scaled hn he r
  push_cast at hscaled
  apply (le_of_mul_le_mul_right (a := (Real.log (n:ℝ))^3) _ hL)
  nlinarith [mul_le_mul_of_nonneg_left hr hE]

noncomputable def remainingError (n r : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n ∧ ¬ r ∣ d),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |discrepancy n d|

lemma split_multiple_error (n r : ℕ) :
    correctedError n r 0 = multipleError n r + remainingError n r := by
  unfold correctedError multipleError remainingError
  simp only [zero_div, ite_self, add_zero]
  let s := (Icc 1 (cutoff n)).filter (fun d => d.Coprime n)
  have h1 : (Icc 1 (cutoff n)).filter (fun d => d.Coprime n ∧ r ∣ d) = s.filter (r ∣ ·) := by
    ext d; simp [s,and_assoc]
  have h2 : (Icc 1 (cutoff n)).filter (fun d => d.Coprime n ∧ ¬ r ∣ d) = s.filter (fun d => ¬r ∣ d) := by
    ext d; simp [s,and_assoc]
  rw [h1, h2, sum_filter_add_sum_filter_not]

/-- On any exceptionally divisible family with conductor at least 10 log³ n,
a numerical bound on the complementary moduli suffices. -/
theorem standard_H2_of_large_conductor
    (h : ∀ n : ℕ, 1000000 < n → Even n → ∃ r : ℕ,
      10*(Real.log n)^3 ≤ r ∧ remainingError n r ≤ (71/500 : ℝ)*n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro n hn he
  obtain ⟨r,hr,hrest⟩ := h n hn he
  have hmain : correctedError n r 0 ≤ (24/125 : ℝ)*n := by
    rw [split_multiple_error]
    linarith [large_conductor_tail hn he hr]
  simpa [correctedError,discrepancy,cutoff] using hmain

/-- Bridge to the exact filtered, 1/5-budget held step. The project's finite
subgoal and a corrected or complementary distribution estimate remain inputs. -/
theorem original_step_of_alternatives
    (hf : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1)
    (h : ∀ n : ℕ, 1000000 < n → Even n →
      (∃ (r : ℕ) (β b : ℝ), 1/2 ≤ β ∧ β ≤ 1 ∧ 36 ≤ (1-β)^2*r ∧
        |b| ≤ (n:ℝ)^β/β ∧ correctedError n r b ≤ (24/125-1/36 : ℝ)*n) ∨
      (∃ r : ℕ, 10*(Real.log n)^3 ≤ r ∧ remainingError n r ≤ (71/500 : ℝ)*n)) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 := by
  apply OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.main hf
  intro n hn he
  rcases h n hn he with ⟨r,β,b,hhalf,hβ,hgap,hb,herr⟩ | ⟨r,hr,hrest⟩
  · have hW := conductor_weight_nonneg n (cutoff n) r
    have hc := (mul_le_mul_of_nonneg_left hb hW).trans (exceptional_power_budget hn he hhalf hβ hgap)
    have hh := remove_correction n r b
    have hz : correctedError n r 0 ≤ (24/125:ℝ)*n := by linarith
    simpa [correctedError,discrepancy,cutoff] using hz
  · have hz : correctedError n r 0 ≤ (24/125:ℝ)*n := by
      rw [split_multiple_error]
      linarith [large_conductor_tail hn he hr]
    simpa [correctedError,discrepancy,cutoff] using hz

#print axioms GoldbachConductor.large_conductor_tail
#print axioms GoldbachConductor.standard_H2_of_large_conductor
#print axioms GoldbachConductor.original_step_of_alternatives
end GoldbachConductor
