import Mathlib

/-! # The Abel limit of the logarithmically weighted prime series in a reduced residue class

The pole identity and bounded prime-power remainder come from Mathlib's proof of
Dirichlet's theorem in `Mathlib.NumberTheory.LSeries.PrimesInAP`.
-/

namespace A399669
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Complex LSeries
open scoped LSeries.notation

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- The real part of Mathlib's regular term at the pole. -/
private theorem full_series (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    ∑' n, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
    LSeries, term]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

private theorem full_abel (ha : IsUnit a) :
    Tendsto (fun u : ℝ => u * ∑' n, residueClass a n / (n : ℝ) ^ (1+u))
      (𝓝[>] 0) (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : ContinuousOn (fun x : ℝ => (LFunctionResidueClassAux a x).re) (Set.Ici 1) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ => trivial) |>.comp continuous_ofReal.continuousOn fun x hx => by exact hx
  have h0 : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun u : ℝ => 1+u) (𝓝[>] 0) (𝓝[≥] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_const_nhds (x := (1:ℝ))).add h0,
      (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).mono (fun u (hu : 0<u) => by show 1 ≤ 1+u; linarith)⟩
  have haux := hc.continuousWithinAt (show 1 ∈ Set.Ici (1:ℝ) by simp) |>.tendsto.comp hu
  have hx : Tendsto (fun u : ℝ => u*(LFunctionResidueClassAux a (1+u : ℝ)).re + (q.totient:ℝ)⁻¹)
      (𝓝[>] 0) (𝓝 (q.totient:ℝ)⁻¹) := by simpa [Function.comp_def] using (h0.mul haux).add_const (q.totient:ℝ)⁻¹
  refine hx.congr' ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).mono ?_)
  intro u (hu : 0<u)
  dsimp
  rw [full_series ha (by linarith : 1 < 1+u), add_sub_cancel_left, mul_add]
  field_simp

/-- Only primes contribute to the residue of the pole. -/
theorem prime_abel (ha : IsUnit a) :
    Tendsto (fun u : ℝ => u * ∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1+u))
      (𝓝[>] 0) (𝓝 (q.totient : ℝ)⁻¹) := by
  let rem := fun (u : ℝ) (n : ℕ) => (if n.Prime then 0 else residueClass a n) / (n:ℝ)^(1+u)
  let maj := fun n : ℕ => (if n.Prime then 0 else residueClass a n) / (n:ℝ)
  have hm : Summable maj := summable_residueClass_non_primes_div a
  have hnon (u : ℝ) (n : ℕ) : 0 ≤ rem u n := by dsimp [rem]; positivity [residueClass_nonneg a n]
  have hle {u : ℝ} (hu : 0<u) (n : ℕ) : rem u n ≤ maj n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [rem,maj]
    apply div_le_div_of_nonneg_left (by positivity [residueClass_nonneg a n]) (by exact_mod_cast hn)
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hr {u : ℝ} (hu : 0<u) : Summable (rem u) := hm.of_nonneg_of_le (hnon u) (hle hu)
  have h0 : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hrem : Tendsto (fun u : ℝ => u * ∑' n, rem u n) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero'
    · exact (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).mono (fun u (hu : 0<u) => mul_nonneg hu.le (tsum_nonneg (hnon u)))
    · exact (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).mono (fun u (hu : 0<u) => mul_le_mul_of_nonneg_left ((hr hu).tsum_le_tsum (hle hu) hm) hu.le)
    · simpa using h0.mul_const (∑' n, maj n)
  have hf := (full_abel ha).sub hrem
  rw [sub_zero] at hf
  refine hf.congr' ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).mono ?_)
  intro u (hu : 0<u)
  have hall : Summable (fun n => residueClass a n / (n:ℝ)^(1+u)) :=
    summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast (show (1:ℝ)<1+u by linarith)))
  simp only [← mul_sub, ← hall.tsum_sub (hr hu)]
  congr 1
  apply tsum_congr
  intro n
  by_cases hp : n.Prime <;> simp [rem,hp]

end A399669
