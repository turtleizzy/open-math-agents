import Mathlib

namespace OMA.GoldbachProgression

noncomputable def fullTheta (n d : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ d ∣ n - x),
    Real.log (x : ℝ)

noncomputable def coprimeTheta (n d : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x),
    Real.log (x : ℝ)

noncomputable def factorCorrection (n d : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => d ∣ n - p), Real.log (p : ℝ)

lemma theta_split {n : ℕ} (hn : 4 ≤ n) (he : Even n) (d : ℕ) :
    fullTheta n d = coprimeTheta n d + factorCorrection n d := by
  let s := (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ d ∣ n - x)
  have good : s.filter (fun x => Nat.Coprime x n) =
      (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n - x) := by
    ext x
    simp [s, and_assoc, and_left_comm, and_comm]
  have bad : s.filter (fun x => ¬Nat.Coprime x n) =
      n.primeFactors.filter (fun p => d ∣ n - p) := by
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp, hd⟩, hc⟩
      exact ⟨⟨hp, by simpa [hp.coprime_iff_not_dvd] using hc, by omega⟩, hd⟩
    · rintro ⟨⟨hp, hx, _⟩, hd⟩
      have hx2 := hp.two_le
      have hb : x ≤ n - 2 := by
        obtain ⟨k, hk⟩ := he
        have hm : x ∣ 2 * k := by simpa [hk, two_mul] using hx
        rcases hp.dvd_or_dvd hm with h | h
        · have := Nat.le_of_dvd (by decide : 0 < 2) h
          omega
        · have := Nat.le_of_dvd (by omega : 0 < k) h
          omega
      exact ⟨⟨⟨by omega, hb⟩, hp, hd⟩, fun hc => hp.coprime_iff_not_dvd.mp hc hx⟩
  unfold fullTheta coprimeTheta factorCorrection
  rw [← good, ← bad, Finset.sum_filter_add_sum_filter_not]

lemma correction_le_log {n : ℕ} (hn : 0 < n) (d : ℕ) :
    factorCorrection n d ≤ Real.log n := by
  calc
    factorCorrection n d ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log n := by
      apply Real.log_le_log
      · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      · exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma weighted_theta_error {n : ℕ} (hn : 4 ≤ n) (he : Even n) (D : Finset ℕ)
    (w a : ℕ → ℝ) (hw : ∀ d ∈ D, 0 ≤ w d) :
    (∑ d ∈ D, w d * |coprimeTheta n d - a d|) ≤
      (∑ d ∈ D, w d * |fullTheta n d - a d|) + (∑ d ∈ D, w d) * Real.log n := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw d hd)
  have h := theta_split hn he d
  have hc : 0 ≤ factorCorrection n d := by
    apply Finset.sum_nonneg
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)
  calc
    |coprimeTheta n d - a d| = |(fullTheta n d - a d) - factorCorrection n d| := by rw [h]; ring_nf
    _ ≤ |fullTheta n d - a d| + |factorCorrection n d| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hc]; linarith [correction_le_log (by omega : 0 < n) d]

end OMA.GoldbachProgression
