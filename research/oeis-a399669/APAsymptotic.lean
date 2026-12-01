/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in MATHLIB-LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors for the final specializations.
Primary contributors to WeakPNT are credited in that file.
-/
import Mathlib.NumberTheory.Chebyshev
import WeakPNT

/-! The four Chebyshev comparison results below are from mathlib commit
cdb08df4ae069b7f33b0993a5042c7fb4d32b502. They transfer the von Mangoldt
limit to prime counts. The AP specialization is from WeakPNT at the same commit. -/

open Nat hiding log
open ArithmeticFunction hiding log
open ArithmeticFunction.vonMangoldt Real Finset Asymptotics Filter
open scoped Topology

namespace Chebyshev
open Asymptotics Filter in
/-- Prime powers contribute a sublinear error to the Chebyshev functions. -/
theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  apply (isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun x hx => by simpa [id_eq] using congrArg Real.sqrt hx)).2
  apply (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  change (sqrt x)⁻¹=sqrt x/x
  field_simp [hx.ne',(sqrt_pos.2 hx).ne']
  nlinarith [sq_sqrt hx.le]

open Asymptotics Filter in
/-- Restricting to any predicate preserves the sublinear error from prime powers. -/
theorem isLittleO_sum_vonMangoldt_with_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with P n, ArithmeticFunction.vonMangoldt n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' (.of_forall fun x ↦ ?_)).trans_isLittleO isLittleO_psi_sub_theta_id
  rw [Pi.sub_apply, norm_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  split_ifs <;> simp [*, vonMangoldt_apply_prime, abs_of_nonneg]

/-- Replacing the logarithm of each prime by `log x` gives a sublinear error. -/
theorem isLittleO_primeCounting_mul_log_sub_theta :
    (fun x ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

/-- Restricting to any predicate preserves the sublinear error from replacing `log p`
by `log x`. -/
theorem isLittleO_card_prime_with_mul_log_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} : ℝ) * log x -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO isLittleO_primeCounting_mul_log_sub_theta
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnonneg (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hn).2))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, Real.norm_of_nonneg <| sum_nonneg <| by grind]
  calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, _ :=
      sum_le_sum_of_subset_of_nonneg (by grind) (by grind)
    _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x - θ x := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← primesLE_eq_filter_Ioc_zero,
        primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    _ ≤ _ := le_norm_self _

end Chebyshev

open Chebyshev in
/-- **The prime number theorem in arithmetic progressions**, `θ` form.  For `a` coprime to `q`,
`∑ p ≤ x, p ≡ a [MOD q], log p` (over primes `p`) is asymptotic to `x / φ q`. -/
theorem Chebyshev.tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], log p) / x) atTop
      (𝓝 (φ q)⁻¹) := by
  have hψ : Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n) / x) atTop
      (𝓝 (φ q)⁻¹) :=
    (tendsto_sum_modEq_div_atTop ha).congr fun x ↦ by
      rw [sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp
  simpa using (hψ.sub (isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr <| by grind

namespace Nat
open Chebyshev
/-- **The prime number theorem in arithmetic progressions**: for `a` coprime to `q`, the number
`π(x; q, a)` of primes `p ≤ x` with `p ≡ a [MOD q]` satisfies
`π(x; q, a) * log x / x → 1 / φ(q)`. -/
theorem tendsto_card_prime_modEq_mul_log_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} * Real.log x / x) atTop
      (𝓝 (φ q)⁻¹) := by
  simpa using ((tendsto_sum_log_prime_modEq_div_atTop ha).add
    (isLittleO_card_prime_with_mul_log_sum_prime_log_with
      (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr fun x ↦ by grind

/-- Equivalent ratio formulation of the prime number theorem in a reduced residue class. -/
theorem isEquivalent_card_prime_modEq {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} : ℝ)) ~[atTop]
      fun x ↦ x / (q.totient * Real.log x) := by
  have hφ : (q.totient : ℝ) ≠ 0 := mod_cast (totient_pos.mpr (NeZero.pos q)).ne'
  rw [isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (mul_ne_zero hφ (Real.log_pos hx).ne'))]
  convert! ((tendsto_card_prime_modEq_mul_log_div_atTop ha).const_mul (q.totient : ℝ)).congr' ?_
  · field_simp
  · filter_upwards [eventually_gt_atTop 1]
    grind [Pi.div_apply, Real.log_pos]

end Nat
#print axioms Nat.tendsto_card_prime_modEq_mul_log_div_atTop
#print axioms Nat.isEquivalent_card_prime_modEq

namespace A399669
/-- Removing all primes through a fixed threshold preserves the asymptotic
coefficient for the exact prime-counting finset used by the Goldbach argument. -/
theorem primes_through_asymptotic (m a B : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    Tendsto (fun X : ℕ => ((primes_through m a B X).card:ℝ)*Real.log X/X) atTop
      (𝓝 (m.totient:ℝ)⁻¹) := by
  let : NeZero m := ⟨hm.ne'⟩
  let F (X:ℕ) := (Finset.Ioc 0 X).filter fun p => p.Prime ∧ p ≡ a [MOD m]
  have hfull : Tendsto (fun X : ℕ => ((F X).card:ℝ)*Real.log X/X) atTop (𝓝 (m.totient:ℝ)⁻¹) := by
    simpa [F,Function.comp_def] using (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hcard (X : ℕ) (hX : B ≤ X) : (F B).card+(primes_through m a B X).card=(F X).card := by
    have he : (F X).filter (fun p => p≤B) = F B := by
      ext p
      simp only [F,Finset.mem_filter,Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h0,_⟩,hp⟩,hb⟩
        exact ⟨⟨h0,hb⟩,hp⟩
      · rintro ⟨⟨h0,hb⟩,hp⟩
        exact ⟨⟨⟨h0,hb.trans hX⟩,hp⟩,hb⟩
    have hh : (F X).filter (fun p => ¬p≤B) = primes_through m a B X := by
      ext p
      simp only [F,primes_through,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨_,hx⟩,h⟩,hp⟩
        exact ⟨by omega,h.1,h.2,by omega⟩
      · rintro ⟨hx,hp,ha,hb⟩
        exact ⟨⟨⟨hp.pos,by omega⟩,hp,ha⟩,by omega⟩
    rw [←he,←hh]
    exact Finset.card_filter_add_card_filter_not (s:=F X) (fun p => p≤B)
  have hsmall := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul ((F B).card:ℝ)
  rw [mul_zero] at hsmall
  have h := hfull.sub hsmall
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop B] with X hX
  have he : ((F X).card:ℝ)=(F B).card+(primes_through m a B X).card := by exact_mod_cast (hcard X hX).symm
  change ((F X).card:ℝ)*Real.log X/X-((F B).card:ℝ)*(Real.log X/X)=_
  rw [he]
  ring

end A399669
#print axioms A399669.primes_through_asymptotic
