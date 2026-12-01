import ShortDivisorMargin

/-! The exact asymptotic lower constant for the normalized signed short-divisor sum. -/

namespace OMA.GoldbachMainTerm
open Filter Finset Real
open scoped Topology
open OMA.GoldbachProgression.BV

/-- Pointwise comparison in both directions, at the literal catalogue cutoff. -/
theorem abs_short_main_error (n : ℕ) :
    |shortSum n - (n:ℝ)*mainTerm n (mainCut n)| ≤ projectError n := by
  let S := (Icc 1 (mainCut n)).filter (fun d => d.Coprime n)
  let w (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)*Real.log d
  let f (d : ℕ) : ℝ := ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x
  rw [mainTerm_eq_project]
  change |-(∑ d ∈ S,w d*f d) - (n:ℝ)*(-(∑ d ∈ S,w d/d.totient))| ≤
    ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| *Real.log d*|f d-n/d.totient|
  rw [mul_neg,neg_sub_neg,mul_sum,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro d _
  rw [show (n:ℝ)*(w d/d.totient)-w d*f d = -(w d*(f d-n/d.totient)) by ring,
    abs_neg, abs_mul]
  simp [w,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg d)]

private theorem error_below {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, Even n → projectError n ≤ δ*n := by
  obtain ⟨C,_,hC⟩ := weighted_error_log_saving 1
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/δ)
  filter_upwards [ht,hC,eventually_ge_atTop 2] with n hl hn hn2 he
  have hp : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have h : C ≤ log n * δ := (div_le_iff₀ hd).mp hl
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ C*n := by simpa using hn he
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]


/-- The normalized short-divisor sum has the same sharp liminf as its main term. -/
theorem even_shortSum_liminf :
    liminf (fun k : ℕ => shortSum (2*k) / ((2*k:ℕ):ℝ)) atTop = ∑' r : ℕ, tailKernel 2 r := by
  let u (k : ℕ) := shortSum (2*k) / ((2*k:ℕ):ℝ)
  let G := ∑' r : ℕ, tailKernel 2 r
  have htwo : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with k hk using (by omega)
  have low {a : ℝ} (ha : a<G) : ∀ᶠ k : ℕ in atTop, a<u k := by
    filter_upwards [htwo.eventually (eventual_short_above_mass ha),eventually_gt_atTop 0] with k hk hk0
    exact (lt_div_iff₀ (by positivity : (0:ℝ)<((2*k:ℕ):ℝ))).mpr (hk ⟨k, by omega⟩)
  have hp : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hsub : Tendsto (fun k : ℕ => mainTerm (2*2^k) (mainCut (2*2^k))) atTop (𝓝 G) := by
    simpa only [G,pow_succ,mul_comm (2:ℕ)] using powers_two_mass_limit
  have high {b : ℝ} (hb : G<b) : ∃ᶠ k : ℕ in atTop, u k < b := by
    let e := (b-G)/3
    have he : 0<e := by dsimp [e]; linarith
    apply hp.frequently
    apply Eventually.frequently
    filter_upwards [hsub.eventually (eventually_lt_nhds (show G<G+e by linarith)),
      (htwo.comp hp).eventually (error_below he)] with k hmain herr
    let n := 2*2^k
    have hpos : 0<(n:ℝ) := by dsimp [n]; positivity
    have hen : Even n := ⟨2^k,by dsimp [n]; omega⟩
    have h1 : projectError n ≤ e*n := herr hen
    have h2 := (le_abs_self _).trans (abs_short_main_error n)
    have h3 : mainTerm n (mainCut n) < G+e := hmain
    change shortSum n / (n:ℝ) < b
    apply (div_lt_iff₀ hpos).mpr
    have h4 := mul_lt_mul_of_pos_left h3 hpos
    have h5 := mul_lt_mul_of_pos_right (show G+e+e<b by dsimp [e]; linarith) hpos
    nlinarith
  have hb : atTop.IsBoundedUnder (· ≥ ·) u :=
    isBoundedUnder_of_eventually_ge ((low (by dsimp [G]; linarith [base_kernel_mass_margin] : 0<G)).mono (fun _ h => h.le))
  have hc : atTop.IsCoboundedUnder (· ≥ ·) u :=
    IsCoboundedUnder.of_frequently_le ((high (show G<G+1 by linarith)).mono (fun _ h => h.le))
  exact le_antisymm ((liminf_le_iff hc hb).mpr (fun _ => high)) ((le_liminf_iff hc hb).mpr (fun _ => low))

#print axioms abs_short_main_error
#print axioms even_shortSum_liminf
end OMA.GoldbachMainTerm
