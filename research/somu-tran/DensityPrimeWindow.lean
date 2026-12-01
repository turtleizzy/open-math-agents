import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime counts and reciprocal mass in power windows

Abel summation of Chebyshev's explicit lower bound for the prime-counting function
gives a lower bound uniform in the starting integer of the window.
-/

open Finset MeasureTheory Filter
open scoped Nat.Prime

namespace SomuTran.Density

/-- A convenient explicit consequence of Chebyshev's lower estimate. -/
theorem primeCounting_floor_lower {x : ℝ} (hx : 64 ≤ x) :
    x / (4 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hl := Real.log_pos (x := x) (by linarith)
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at ht
    norm_num at ht ⊢
    linarith
  have h8 := Real.log_le_sub_one_of_pos (x := 8) (by norm_num)
  have hd := Real.log_le_sub_one_of_pos (x := (x+2)/8) (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hd
  apply le_trans _ (Chebyshev.pi_ge' (by linarith : 1 < x))
  rw [div_le_div_iff₀ (by positivity) hl]
  have h2x := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x-1 by linarith)
  nlinarith [mul_nonneg hl.le (show 0 ≤ (x-1)*Real.log 2 - Real.log (x+2) - x/4 by
    linarith)]

private theorem prime_indicator_sum (n : ℕ) :
    (∑ p ∈ Icc 0 n, if p.Prime then (1:ℝ) else 0) = (Nat.primeCounting n : ℝ) := by
  have h : (Icc 0 n).filter Nat.Prime = n.primesLE := by
    ext p
    simp [Nat.mem_primesLE]
  rw [← Nat.primesLE_card_eq_primeCounting, ← h, Finset.card_filter]
  push_cast
  rfl

private theorem primeCounting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_one]
  simpa using (Finset.card_filter_le (Ioc 1 n) Nat.Prime).trans
    (show (Ioc 1 n).card ≤ n by rw [Nat.card_Ioc]; omega)

private theorem prime_reciprocal_abel {j N : ℕ} (hj : 1 < j) (hN : j ≤ N) :
    ∑ p ∈ (Ioc j N).filter Nat.Prime, 1/(p:ℝ) =
      (N:ℝ)⁻¹ * N.primeCounting - (j:ℝ)⁻¹ * j.primeCounting +
      ∫ x in (j:ℝ)..N, (x^2)⁻¹ * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hjpos : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hder : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.Icc (j:ℝ) N) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hjpos.trans_le hx.1).ne')
  have he := sum_mul_eq_sub_sub_integral_mul' (f := fun x : ℝ => x⁻¹)
    (fun p => if p.Prime then (1:ℝ) else 0) hN
    (fun x hx => differentiableAt_inv (hjpos.trans_le hx.1).ne')
    (by rw [deriv_inv']; exact hder.neg.integrableOn_Icc)
  simp_rw [deriv_inv, prime_indicator_sum, neg_mul] at he
  rw [integral_neg, sub_neg_eq_add, ← intervalIntegral.integral_of_le (by exact_mod_cast hN)] at he
  rw [Finset.sum_filter]
  simpa only [mul_ite, mul_one, mul_zero, one_div] using he

private theorem reciprocal_integral_lower {j N : ℕ} (hj : 64 ≤ j) (hN : j ≤ N) :
    (Real.log (Real.log N) - Real.log (Real.log j)) / 4 ≤
      ∫ x in (j:ℝ)..N, (x^2)⁻¹ * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hjr : (64:ℝ) ≤ j := by exact_mod_cast hj
  have hjN : (j:ℝ) ≤ N := by exact_mod_cast hN
  have hpos {x : ℝ} (h : x ∈ Set.Icc (j:ℝ) N) : 1 < x := by linarith [h.1]
  have hder : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Set.Icc (j:ℝ) N) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (by change x ≠ 0; linarith [hpos hx]))
  have hlog : ContinuousOn (fun x : ℝ => x⁻¹ / Real.log x) (Set.Icc (j:ℝ) N) :=
    (continuousOn_id.inv₀ (fun x hx => by change x ≠ 0; linarith [hpos hx])).div
      (Real.continuousOn_log.mono (fun x hx => by simpa using (show x ≠ 0 by linarith [hpos hx])))
      (fun x hx => (Real.log_pos (hpos hx)).ne')
  have hcalc : (∫ x in (j:ℝ)..N, x⁻¹ / Real.log x) =
      Real.log (Real.log N) - Real.log (Real.log j) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.log (Real.log x)) _ (hlog.intervalIntegrable_of_Icc hjN)
    rw [Set.uIcc_of_le hjN]
    exact fun x hx => (Real.hasDerivAt_log (by linarith [hpos hx])).log (Real.log_pos (hpos hx)).ne'
  have hint := integrableOn_mul_sum_Icc (m := 0) (fun p => if p.Prime then (1:ℝ) else 0)
    (Nat.cast_nonneg j) hder.integrableOn_Icc
  simp_rw [prime_indicator_sum] at hint
  rw [← hcalc, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_mono_on hjN ((hlog.div_const 4).intervalIntegrable_of_Icc hjN)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hjN).2 hint)
  intro x hx
  have hxp : 0 < x := by linarith [hpos hx]
  have hlp := Real.log_pos (hpos hx)
  calc
    x⁻¹ / Real.log x / 4 = (x^2)⁻¹ * (x / (4 * Real.log x)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (primeCounting_floor_lower (hjr.trans hx.1)) (by positivity)

/-- Reciprocal mass of the primes in a fixed power window. -/
theorem prime_window_reciprocal_lower {j K : ℕ} (hj : 64 ≤ j) (hK : 1 ≤ K) :
    Real.log (K:ℝ)/4 - 1 ≤ ∑ p ∈ (Ioc j (j^K)).filter Nat.Prime, 1/(p:ℝ) := by
  have hbase : 1 < (j:ℝ) := by exact_mod_cast (by omega : 1 < j)
  have hN : j ≤ j^K := by simpa using Nat.pow_le_pow_right (by omega : 0 < j) hK
  rw [prime_reciprocal_abel (by omega) hN]
  have hI := reciprocal_integral_lower hj hN
  rw [Nat.cast_pow, Real.log_pow, Real.log_mul (by exact_mod_cast (by omega : K ≠ 0))
    (Real.log_pos hbase).ne'] at hI
  have hsmall : (j:ℝ)⁻¹ * j.primeCounting ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one (by linarith)]
    exact_mod_cast primeCounting_le_self j
  have hlarge : 0 ≤ ((j^K:ℕ):ℝ)⁻¹ * (Nat.primeCounting (j^K) : ℝ) := by positivity
  rw [Nat.cast_pow] at hlarge ⊢
  linarith


/-- In the same power window the cardinality is at least one eighth of the
Chebyshev order of magnitude. -/
theorem prime_window_card_lower {j K : ℕ} (hj : 64 ≤ j) (hK : 3 ≤ K) (hjK : 8*K ≤ j) :
    ((j^K:ℕ):ℝ) / (8 * Real.log ((j^K:ℕ):ℝ)) ≤
      (((Ioc j (j^K)).filter Nat.Prime).card : ℝ) := by
  have hN : j ≤ j^K := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < j) (show 1 ≤ K by omega)
  have hb : 3 ≤ (j:ℝ) := by exact_mod_cast (by omega : 3 ≤ j)
  have hl : 0 < Real.log ((j^K:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j^K))
  have hpi := primeCounting_floor_lower (x := ((j^K:ℕ):ℝ)) (by exact_mod_cast hj.trans hN)
  rw [Nat.floor_natCast] at hpi
  have hlb := Real.log_le_sub_one_of_pos (x := (j:ℝ)) (by linarith)
  have hcube : (j:ℝ)^3 ≤ (j:ℝ)^K := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < j) hK
  have hscale : 8 * (K:ℝ) ≤ j := by exact_mod_cast hjK
  have herr : (j:ℝ) ≤ ((j^K:ℕ):ℝ) / (8 * Real.log ((j^K:ℕ):ℝ)) := by
    rw [le_div_iff₀ (by positivity), Nat.cast_pow, Real.log_pow]
    calc
      _ ≤ (8*(K:ℝ))*(j:ℝ)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)*(K:ℝ) by positivity)
          (show 0 ≤ (j:ℝ)-Real.log j by linarith)]
      _ ≤ (j:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hscale (sq_nonneg (j:ℝ))]
      _ ≤ _ := hcube
  have hset : (Ioc j (j^K)).filter Nat.Prime = (j^K).primesLE \ j.primesLE := by
    apply Finset.ext
    intro p
    simp only [mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    grind only
  have hcard : (((Ioc j (j^K)).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting (j^K) : ℝ) - Nat.primeCounting j := by
    rw [hset, Finset.card_sdiff_of_subset (Nat.primesLE_mono hN)]
    simp only [Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_sub (Nat.monotone_primeCounting hN)
  rw [hcard]
  have htriv : (Nat.primeCounting j:ℝ) ≤ j := by exact_mod_cast primeCounting_le_self j
  have heq : ((j^K:ℕ):ℝ) / (4 * Real.log ((j^K:ℕ):ℝ)) =
      2 * (((j^K:ℕ):ℝ) / (8 * Real.log ((j^K:ℕ):ℝ))) := by ring
  linarith

/-- One exponent works simultaneously for any prescribed reciprocal mass and a
Chebyshev-order lower bound on the number of primes, uniformly for large starts. -/
theorem exists_prime_power_window (L : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ j : ℕ in atTop,
      L ≤ ∑ p ∈ (Ioc j (j^K)).filter Nat.Prime, 1/(p:ℝ) ∧
      ((j^K:ℕ):ℝ) / (8 * Real.log ((j^K:ℕ):ℝ)) ≤
        (((Ioc j (j^K)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 3 (Real.exp (4*(L+1))))
  have h3 : 3 ≤ K := by exact_mod_cast (le_max_left _ _).trans hK.le
  have hlog : 4*(L+1) ≤ Real.log (K:ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < K))).2
      ((le_max_right _ _).trans hK.le)
  refine ⟨K, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (max 64 (8*K))] with j hj
  have hj64 := (le_max_left _ _).trans hj
  exact ⟨(show L ≤ Real.log (K:ℝ)/4-1 by linarith).trans
    (prime_window_reciprocal_lower hj64 (by omega)),
    prime_window_card_lower hj64 h3 ((le_max_right _ _).trans hj)⟩

end SomuTran.Density

#print axioms SomuTran.Density.prime_window_reciprocal_lower
#print axioms SomuTran.Density.prime_window_card_lower
#print axioms SomuTran.Density.exists_prime_power_window
