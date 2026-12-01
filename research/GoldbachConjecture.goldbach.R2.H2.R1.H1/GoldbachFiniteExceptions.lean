import ShortDivisorsAsymptotic
import MainTermHundredMillion
import ShortDivisorsMillion

/-! Joint finite localization for the weighted main term, progression
error, and the short-divisor parent in the Goldbach catalogue. -/

namespace OMA.GoldbachMainTerm
open Filter Finset

abbrev shortBoundAt (n : ℕ) : Prop :=
    (4/5:ℝ)*n < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
      (fun d => Nat.Coprime d n), (ArithmeticFunction.moebius d : ℝ)*Real.log d *
      ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x)

abbrev progressionBoundAt (n : ℕ) : Prop :=
  OMA.GoldbachProgression.BV.projectError n ≤ (1:ℝ)/5*n

/-- The open finite interval containing every remaining counterexample, and
the exact interval that suffices to establish the universal target. -/
def exceptionWindow (P : ℕ → Prop) (B M : ℕ) : Prop :=
  (∀ n : ℕ, 50000<n → Even n → ¬P n → B<n ∧ n<M) ∧
  ((∀ n : ℕ, 50000<n → Even n → P n) ↔ ∀ n : ℕ, B<n → n<M → Even n → P n)

private theorem make_window {P : ℕ → Prop} {B M : ℕ} (hb : 50000 ≤ B)
    (hfinite : ∀ n, 50000<n → n≤B → Even n → P n)
    (htail : ∀ n, M≤n → Even n → P n) : exceptionWindow P B M := by
  have exc {n : ℕ} (hn : 50000<n) (he : Even n) (h : ¬P n) : B<n ∧ n<M := by
    constructor
    · by_contra! hle; exact h (hfinite n hn hle he)
    · by_contra! hle; exact h (htail n hle he)
  refine ⟨fun n hn he => exc hn he, fun h n hn _ => h n (by omega), ?_⟩
  intro h n hn he
  by_contra hn'
  obtain ⟨h₁,h₂⟩ := exc hn he hn'
  exact hn' (h n h₁ h₂ he)

/-- One finite upper endpoint works simultaneously for all three literal
catalogue inequalities. The checked lower endpoints differ between them. -/
theorem simultaneous_finite_windows :
    ∃ M : ℕ, 100000000 ≤ M ∧
      exceptionWindow mainStatement 100000000 M ∧
      exceptionWindow progressionBoundAt 1000000 M ∧
      exceptionWindow shortBoundAt 1000000 M := by
  have hj : ∀ᶠ n : ℕ in atTop, Even n → mainStatement n ∧ progressionBoundAt n ∧ shortBoundAt n := by
    filter_upwards [eventual_catalogue_H1, OMA.GoldbachProgression.BV.eventual_catalogue_H2,
      eventual_short_divisors] with n hm hp hs he using ⟨hm he,hp he,hs he⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hj
  let M := max N 100000000
  have tail (n : ℕ) (hn : M≤n) := hN n ((le_max_left ..).trans hn)
  exact ⟨M, le_max_right ..,
    make_window (by decide) (fun _ => main_term_through_hundred_million) (fun n hn he => (tail n hn he).1),
    make_window (by decide) (fun n => GoldbachFinite.all_finite_inputs n) (fun n hn he => (tail n hn he).2.1),
    make_window (by decide) (fun _ => short_divisors_through_million) (fun n hn he => (tail n hn he).2.2)⟩

/-- At one common finite endpoint, checking precisely the three remaining
intervals is equivalent to the three propositions defined by the official reductions. -/
theorem official_finite_windows :
    ∃ M : ℕ, 100000000 ≤ M ∧
      (OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 ↔
        ∀ n, 100000000<n → n<M → Even n → mainStatement n) ∧
      (OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 ↔
        ∀ n, 1000000<n → n<M → Even n → progressionBoundAt n) ∧
      (OMA.R_GoldbachConjecture_goldbach_R2.H2 ↔
        ∀ n, 1000000<n → n<M → Even n → shortBoundAt n) := by
  obtain ⟨M,hM,hm,hp,hs⟩ := simultaneous_finite_windows
  exact ⟨M,hM,hm.2,hp.2,hs.2⟩

#print axioms simultaneous_finite_windows
#print axioms official_finite_windows

end OMA.GoldbachMainTerm
