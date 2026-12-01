import ConductorTail
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Finite Fourier expansion of the exact ordinary prime sum in the Goldbach
progression-error subgoal. Passing to the inducing primitive character costs
at most log d per character because only primes occur in the sum. -/

namespace GoldbachConductor
open Finset DirichletCharacter

noncomputable section

def thetaTwist {d : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ p ∈ (range (X+1)).filter Nat.Prime, χ (p : ZMod d) * (Real.log p : ℂ)

open Classical in
def thetaMoment {d : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
  ‖thetaTwist X χ - if χ = 1 then (X : ℂ) else 0‖

theorem fourier_discrepancy {d n : ℕ} [NeZero d] (h : n.Coprime d) :
    (d.totient : ℂ) * (discrepancy n d : ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ *
        (thetaTwist n χ - if χ = 1 then (n : ℂ) else 0) := by
  classical
  let P := (range (n+1)).filter Nat.Prime
  have hu := (ZMod.isUnit_iff_coprime n d).mpr h
  have hu' : IsUnit (n : ZMod d)⁻¹ := by
    rw [← hu.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
  have h4 : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr
    (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
  have hs : ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * thetaTwist n χ =
      ∑ p ∈ P, if Nat.ModEq d p n then (d.totient : ℂ) * (Real.log p : ℂ) else 0 := by
    simp only [thetaTwist, mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_mul, sum_char_inv_mul_char_eq ℂ hu]
    by_cases hp : Nat.ModEq d p n
    · simp [hp, (ZMod.natCast_eq_natCast_iff n p d).mpr hp.symm]
    · have hn : ¬ (n : ZMod d) = p := fun hh => hp ((ZMod.natCast_eq_natCast_iff n p d).mp hh).symm
      rw [if_neg hn, zero_mul, if_neg hp]
  have hmain : (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ *
      (if χ = 1 then (n : ℂ) else 0)) = n := by
    simp [mul_ite, MulChar.one_apply hu']
  simp only [mul_sub, sum_sub_distrib, hs, hmain]
  unfold discrepancy
  push_cast
  rw [mul_sub, mul_div_cancel₀ _ h4]
  congr 1
  rw [mul_sum]
  change _ = ∑ p ∈ (range (n+1)).filter Nat.Prime, _
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h₁ : p.Prime <;> by_cases h₂ : Nat.ModEq d p n <;> simp [h₁,h₂]

theorem discrepancy_le_moments {d n : ℕ} [NeZero d] (h : n.Coprime d) :
    (d.totient : ℝ) * |discrepancy n d| ≤ ∑ χ : DirichletCharacter ℂ d, thetaMoment n χ := by
  classical
  have hx := congrArg norm (fourier_discrepancy h)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hx
  rw [hx]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro χ _
  rw [norm_mul]
  unfold thetaMoment
  split_ifs <;> exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (n : ZMod d)⁻¹)

private theorem factor_logs_le {d : ℕ} (hd : d ≠ 0) :
    ∑ p ∈ d.primeFactors, Real.log p ≤ Real.log d := by
  calc
    _ = Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ _ := by
      apply Real.log_le_log
      · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)

theorem primitive_theta_loss {d : ℕ} [NeZero d] (X : ℕ) (χ : DirichletCharacter ℂ d) :
    ‖thetaTwist X χ - thetaTwist X χ.primitiveCharacter‖ ≤ Real.log d := by
  classical
  let P := (range (X+1)).filter Nat.Prime
  have hd : d ≠ 0 := NeZero.ne d
  unfold thetaTwist
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ p ∈ P, if p ∣ d then Real.log p else 0 := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).2
      by_cases h : p ∣ d
      · have hu : ¬IsUnit (p : ZMod d) := by
          simpa [ZMod.isUnit_iff_coprime, hp'.coprime_iff_not_dvd] using h
        rw [χ.map_nonunit hu, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_natCast_nonneg p), if_pos h]
        exact mul_le_of_le_one_left (Real.log_natCast_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      · have hc : IsCoprime (p : ℤ) (d : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hp'.coprime_iff_not_dvd.mpr h)
        have he := χ.primitiveCharacter_apply_of_isCoprime hc
        push_cast at he
        simp [he,h]
    _ = ∑ p ∈ P.filter (· ∣ d), Real.log p := (sum_filter ..).symm
    _ ≤ ∑ p ∈ d.primeFactors, Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hP,hp⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hP).2,hp,hd⟩
      · intro p _ _
        exact Real.log_natCast_nonneg _
    _ ≤ _ := factor_logs_le hd

theorem primitive_moment_loss {d : ℕ} [NeZero d] (X : ℕ) (χ : DirichletCharacter ℂ d) :
    thetaMoment X χ ≤ thetaMoment X χ.primitiveCharacter + Real.log d := by
  classical
  have h : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro hh
      rw [← χ.changeLevel_primitiveCharacter, hh, map_one]
    · rintro rfl
      exact primitiveCharacter_one
  unfold thetaMoment
  rw [if_congr h rfl rfl]
  have hz (z : ℂ) : ‖thetaTwist X χ - z‖ ≤ ‖thetaTwist X χ.primitiveCharacter - z‖ + Real.log d := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (thetaTwist X χ) (thetaTwist X χ.primitiveCharacter) z
    linarith [primitive_theta_loss X χ]
  split_ifs <;> apply hz

open Classical in
def primitiveMoment (n r : ℕ) : ℝ :=
  ∑ ψ : DirichletCharacter ℂ r with ψ.IsPrimitive, thetaMoment n ψ

theorem inducing_moment_sum_le (n d : ℕ) (hd : d ≠ 0) :
    ∑ χ : DirichletCharacter ℂ d, thetaMoment n χ.primitiveCharacter ≤
      ∑ r ∈ d.divisors, primitiveMoment n r := by
  classical
  let F : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun t => thetaMoment n t.2
  let f : DirichletCharacter ℂ d → Σ r : ℕ, DirichletCharacter ℂ r :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let g : (Σ r : ℕ, DirichletCharacter ℂ r) → DirichletCharacter ℂ d := fun t =>
    if hr : t.1 ∣ d then changeLevel hr t.2 else 1
  have hinj : Function.Injective f := by
    apply Function.LeftInverse.injective (g := g)
    intro χ
    simp [f,g,χ.conductor_dvd_level,χ.changeLevel_primitiveCharacter]
  let S := d.divisors.sigma (fun r => (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive))
  have hsub : univ.image f ⊆ S := by
    intro t ht
    obtain ⟨χ,_,rfl⟩ := mem_image.mp ht
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hd⟩,
      mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ t ∈ univ.image f, F t := (sum_image hinj.injOn).symm
    _ ≤ ∑ t ∈ S, F t := sum_le_sum_of_subset_of_nonneg hsub (by intros; exact norm_nonneg _)
    _ = _ := by rw [show S = _ from rfl, sum_sigma]; rfl

theorem discrepancy_le_primitive {n d : ℕ} [NeZero d] (hc : n.Coprime d) :
    (d.totient : ℝ)*|discrepancy n d| ≤
      (∑ r ∈ d.divisors, primitiveMoment n r) + d.totient * Real.log d := by
  classical
  refine (discrepancy_le_moments hc).trans ?_
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ d, (thetaMoment n χ.primitiveCharacter + Real.log d) :=
      sum_le_sum (fun χ _ => primitive_moment_loss n χ)
    _ = (∑ χ : DirichletCharacter ℂ d, thetaMoment n χ.primitiveCharacter) + d.totient * Real.log d := by
      rw [sum_add_distrib]; simp [hcard]
    _ ≤ _ := add_le_add_left (inducing_moment_sum_le n d (NeZero.ne d)) _


def imprimitiveCost (n : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * Real.log d

/-- The complete ordinary progression error is bounded by primitive character
moments, weighted by their exact conductor weights, and the explicit cost
of replacing imprimitive characters on primes dividing their level. -/
theorem ordinary_le_primitive_moments (n : ℕ) :
    correctedError n 1 0 ≤ imprimitiveCost n +
      ∑ r ∈ Icc 1 (cutoff n), conductorWeight n (cutoff n) r * primitiveMoment n r := by
  classical
  let D := cutoff n
  let R := Icc 1 D
  let S := R.filter (fun d => d.Coprime n)
  let w (d : ℕ) := |(ArithmeticFunction.moebius d : ℝ)| * Real.log d
  have ds {d : ℕ} (hd : d ∈ S) : 0 < d ∧ d ≤ D ∧ d.Coprime n := by
    obtain ⟨hI,hc⟩ := mem_filter.mp hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hI
    exact ⟨h1,h2,hc⟩
  have hw (d : ℕ) : 0 ≤ w d := mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)
  have hdiv {d : ℕ} (hd : d ∈ S) : d.divisors = R.filter (· ∣ d) := by
    ext r
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, R]
    exact ⟨fun ⟨hr,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hr (ds hd).1,
      (Nat.le_of_dvd (ds hd).1 hr).trans (ds hd).2.1⟩,hr⟩,
      fun ⟨_,hr⟩ => ⟨hr,(ds hd).1.ne'⟩⟩
  have hs : ∑ d ∈ S, (w d / d.totient) * (∑ r ∈ d.divisors, primitiveMoment n r) =
      ∑ r ∈ R, conductorWeight n D r * primitiveMoment n r := by
    calc
      _ = ∑ d ∈ S, ∑ r ∈ R, if r ∣ d then w d / d.totient * primitiveMoment n r else 0 := by
        apply sum_congr rfl
        intro d hd
        rw [hdiv hd, mul_sum, sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        have hset : (Icc 1 D).filter (fun d => d.Coprime n ∧ r ∣ d) = S.filter (r ∣ ·) := by
          ext d; simp [S,R,and_assoc]
        rw [conductorWeight,hset,sum_mul]
        conv_rhs => rw [sum_filter]
  have step : ∑ d ∈ S, w d * |discrepancy n d| ≤
      ∑ d ∈ S, (w d * Real.log d + (w d / d.totient) * (∑ r ∈ d.divisors, primitiveMoment n r)) := by
    apply sum_le_sum
    intro d hd
    let : NeZero d := ⟨(ds hd).1.ne'⟩
    have hphi : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr (ds hd).1
    have hh := mul_le_mul_of_nonneg_left (discrepancy_le_primitive (ds hd).2.2.symm)
      (div_nonneg (hw d) hphi.le)
    field_simp [hphi.ne'] at hh ⊢
    nlinarith
  rw [sum_add_distrib, hs] at step
  simpa [correctedError, imprimitiveCost, S, R, D, w] using step

/-- A uniform debit for all imprimitive characters combined. -/
theorem imprimitive_cost_bound {n : ℕ} (hn : 1000000 < n) (he : Even n) :
    imprimitiveCost n ≤ (n : ℝ)/250 := by
  classical
  let D := cutoff n
  let S := (Icc 1 D).filter (fun d => d.Coprime n)
  let K := (D+1)/2
  have hs {d : ℕ} (hd : d ∈ S) : 0 < d ∧ d ≤ D ∧ Odd d := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hd
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,(hc.of_dvd_right he.two_dvd).odd_of_right⟩
  have hsum : (∑ d ∈ S, Real.log d) ≤ (K:ℝ)*Real.log K :=
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.odd_log_sum_jensen D S (fun _ hd => hs hd)
  have hbudget : ((K:ℝ)*Real.log K)*Real.log n ≤ (n:ℝ)/125 :=
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.goldbach_jensen_budget_million hn
  have hDs : D^2 ≤ n := (Nat.sqrt_le' _).trans (Nat.div_le_self _ _)
  calc
    _ ≤ ∑ d ∈ S, Real.log d * (Real.log n / 2) := by
      apply sum_le_sum
      intro d hd
      have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hsq : (d:ℝ)^2 ≤ n := by
        exact_mod_cast (Nat.pow_le_pow_left (hs hd).2.1 2).trans hDs
      have hpos : (0:ℝ)<d := by exact_mod_cast (hs hd).1
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<(d:ℝ)^2) hsq
      rw [Real.log_pow] at hlog
      norm_num at hlog
      apply mul_le_mul (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hμ)
        (by linarith : Real.log d ≤ Real.log n / 2) (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = (∑ d ∈ S, Real.log d)*(Real.log n / 2) := (sum_mul ..).symm
    _ ≤ ((K:ℝ)*Real.log K)*(Real.log n / 2) :=
      mul_le_mul_of_nonneg_right hsum (by linarith [Real.log_natCast_nonneg n])
    _ ≤ _ := by linarith

/-- A bound for the primitive theta moments now implies the literal
infinite-range ordinary H2 in the proposed fork reduction. -/
theorem standard_H2_of_primitive_moments
    (h : ∀ n : ℕ, 1000000 < n → Even n →
      (∑ r ∈ Icc 1 (cutoff n), conductorWeight n (cutoff n) r * primitiveMoment n r)
        ≤ (47/250 : ℝ)*n) : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro n hn he
  have hz : correctedError n 1 0 ≤ (24/125 : ℝ)*n := by
    linarith [ordinary_le_primitive_moments n, imprimitive_cost_bound hn he, h n hn he]
  simpa [correctedError,discrepancy,cutoff] using hz

/-- A tail use of the primitive moment estimate, preserving the original
progression error and its cancellation below the chosen threshold. -/
theorem standard_H2_of_tail_moments (Y : ℕ)
    (hfinite : ∀ n : ℕ, 1000000 < n → n ≤ Y → Even n →
      correctedError n 1 0 ≤ (24/125 : ℝ)*n)
    (htail : ∀ n : ℕ, 1000000 < n → Y < n → Even n →
      (∑ r ∈ Icc 1 (cutoff n), conductorWeight n (cutoff n) r * primitiveMoment n r)
        ≤ (47/250 : ℝ)*n) : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  intro n hn he
  have hz : correctedError n 1 0 ≤ (24/125 : ℝ)*n := by
    rcases le_or_gt n Y with h | h
    · exact hfinite n hn h he
    · linarith [ordinary_le_primitive_moments n, imprimitive_cost_bound hn he, htail n hn h he]
  simpa [correctedError,discrepancy,cutoff] using hz

#print axioms standard_H2_of_tail_moments
#print axioms imprimitive_cost_bound
#print axioms ordinary_le_primitive_moments
#print axioms standard_H2_of_primitive_moments
#print axioms fourier_discrepancy
#print axioms primitive_moment_loss
end
end GoldbachConductor
