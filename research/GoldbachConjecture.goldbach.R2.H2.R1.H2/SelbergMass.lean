import ConductorWeight
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Harmonic.Bounds

namespace GoldbachConductor

open Finset

private noncomputable def localFactor (p : ℕ) : ℝ := ((p : ℝ) * ((p-1 : ℕ) : ℝ))⁻¹

private lemma prime_factor_product {k : ℕ} (hk : Squarefree k) :
    (∏ p ∈ k.primeFactors, localFactor p) = mass k / k := by
  have hφ : k.totient = ∏ p ∈ k.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hk,
      Nat.div_self (Nat.pos_of_ne_zero hk.ne_zero), one_mul]
  simp only [localFactor, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    ← Nat.cast_prod, ← hφ, mass]
  rw [show (∏ p ∈ k.primeFactors, (p : ℝ)) = k by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk]]
  ring

private lemma factor_sum (Y : ℕ) : ∑ p ∈ Icc 2 Y, localFactor p ≤ 1 := by
  suffices h : ∑ p ∈ Icc 2 (Y+1), localFactor p = 1 - ((Y+1 : ℕ) : ℝ)⁻¹ by
    calc
      _ ≤ ∑ p ∈ Icc 2 (Y+1), localFactor p := sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (by intros; unfold localFactor; positivity)
      _ ≤ 1 := by rw [h]; exact sub_le_self _ (by positivity)
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ Y+1+1), ih]
    simp only [localFactor, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private lemma normalized_mass_sum (Y : ℕ) :
    ∑ k ∈ squarefreeUpTo Y, mass k / k ≤ Real.exp 1 := by
  classical
  let s := squarefreeUpTo Y
  have inj : Set.InjOn Nat.primeFactors (↑s) := by
    intro a ha b hb h
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    exact (Nat.prod_primeFactors_of_squarefree ha').symm.trans
      ((congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h).trans (Nat.prod_primeFactors_of_squarefree hb'))
  have sub : s.image Nat.primeFactors ⊆ (Icc 2 Y).powerset := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    apply mem_powerset.mpr
    intro p hp
    have hkI := (mem_Icc.mp (mem_filter.mp hk).1)
    have hp' := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hp'.1.two_le,(Nat.le_of_dvd hkI.1 hp'.2.1).trans hkI.2⟩
  calc
    _ = ∑ k ∈ s, ∏ p ∈ k.primeFactors, localFactor p := by
      apply sum_congr rfl
      intro k hk
      exact (prime_factor_product (mem_filter.mp hk).2).symm
    _ = ∑ v ∈ s.image Nat.primeFactors, ∏ p ∈ v, localFactor p := (sum_image (f := fun v : Finset ℕ => ∏ p ∈ v, localFactor p) inj).symm
    _ ≤ ∑ v ∈ (Icc 2 Y).powerset, ∏ p ∈ v, localFactor p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intros
      exact prod_nonneg (by intros; unfold localFactor; positivity)
    _ = ∏ p ∈ Icc 2 Y, (1+localFactor p) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ p ∈ Icc 2 Y, localFactor p) :=
      Real.prod_one_add_le_exp_sum _ (by intros; unfold localFactor; positivity)
    _ ≤ _ := Real.exp_le_exp.mpr (factor_sum Y)

private lemma multiples_harmonic {Y e : ℕ} (s : Finset ℕ)
    (hs : ∀ m ∈ s, 0<m ∧ m≤Y ∧ e ∣ m) :
    (∑ m ∈ s, (m : ℝ)⁻¹) ≤ (e : ℝ)⁻¹ * harmonic Y := by
  classical
  have he {m : ℕ} (hm : m ∈ s) := (hs m hm).2.2
  have inj : Set.InjOn (fun m : ℕ => m/e) (↑s) := by
    intro m hm n hn h
    exact (Nat.div_mul_cancel (he hm)).symm.trans
      ((congrArg (fun k => k*e) h).trans (Nat.div_mul_cancel (he hn)))
  have hsub : s.image (fun m => m/e) ⊆ Icc 1 Y := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hm0,hmY,hem⟩ := hs m hm
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hem) hm0,
      (Nat.div_le_self _ _).trans hmY⟩
  have hbound : (∑ k ∈ s.image (fun m => m/e), (k : ℝ)⁻¹) ≤ harmonic Y := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  calc
    _ = (e : ℝ)⁻¹ * ∑ k ∈ s.image (fun m => m/e), (k : ℝ)⁻¹ := by
      rw [sum_image inj, mul_sum]
      apply sum_congr rfl
      intro m hm
      have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.div_mul_cancel (he hm))
      push_cast at h
      rw [← h]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

theorem selberg_le_log (Y : ℕ) : selberg Y ≤ Real.exp 1 * (1+Real.log Y) := by
  classical
  let s := squarefreeUpTo Y
  have hs {m : ℕ} (hm : m ∈ s) : 0<m ∧ m≤Y ∧ Squarefree m := by
    obtain ⟨hI,hs⟩ := mem_filter.mp hm
    exact ⟨(mem_Icc.mp hI).1,(mem_Icc.mp hI).2,hs⟩
  have hdiv {m : ℕ} (hm : m ∈ s) : s.filter (· ∣ m) = m.divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_,he⟩
      exact ⟨he,(hs hm).1.ne'⟩
    · rintro ⟨he,_⟩
      obtain ⟨hm0,hmY,hms⟩ := hs hm
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he hm0,
        (Nat.le_of_dvd hm0 he).trans hmY⟩,hms.squarefree_of_dvd he⟩, he⟩
  calc
    selberg Y = ∑ m ∈ s, ∑ e ∈ s, if e ∣ m then mass e * (m : ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro m hm
      rw [← Finset.sum_filter, hdiv hm, ← sum_mul, divisor_mass (hs hm).2.2]
      unfold mass
      field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (hs hm).1.ne']
    _ = ∑ e ∈ s, mass e * ∑ m ∈ s.filter (e ∣ ·), (m : ℝ)⁻¹ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [mul_sum, sum_filter]
    _ ≤ ∑ e ∈ s, (mass e / e) * harmonic Y := by
      apply sum_le_sum
      intro e he
      rw [div_eq_mul_inv, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold mass; positivity)
      apply multiples_harmonic
      intro m hm
      obtain ⟨hms,hem⟩ := mem_filter.mp hm
      exact ⟨(hs hms).1,(hs hms).2.1,hem⟩
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul (normalized_mass_sum Y) (harmonic_le_one_add_log _)
        (by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]; exact sum_nonneg (by intros; positivity)) (Real.exp_pos _).le

theorem conductor_weight_log_bound {n D r : ℕ} (hn : Even n) :
    conductorWeight n D r * (2*r : ℕ) ≤
      Real.log D * (Real.exp 1 * (1 + Real.log (2*D : ℕ))) :=
  (conductor_weight_le hn).trans
    (mul_le_mul_of_nonneg_left (selberg_le_log _) (Real.log_natCast_nonneg D))

#print axioms GoldbachConductor.conductor_weight_log_bound
end GoldbachConductor
