import PrimeAbel
import AbelWindow
import WindowCounts

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Complex LSeries

namespace A399669

/-- Simultaneous lower bounds are available at every sufficiently large exponential cutoff. -/
theorem prime_growth (m a C : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*(2:ℝ)^k ≤
      (((Finset.range (3^k+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD m] ∧ C < p)).card : ℝ) := by
  let : NeZero m := ⟨hm.ne'⟩
  let w := fun n : ℕ => if n.Prime then residueClass (a:ZMod m) n else 0
  have hw : w 0 = 0 := by simp [w]
  have hs (u : ℝ) (hu : 0 < u) : Summable fun n => w n/(n:ℝ)^(1+u) := by
    have H : Summable fun n : ℕ => residueClass (a:ZMod m) n/(n:ℝ)^(1+u) :=
      summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one (a:ZMod m)).trans_lt
        (by exact_mod_cast (show (1:ℝ) < 1+u by linarith)))
    apply H.of_nonneg_of_le
    · intro n; dsimp [w];positivity [residueClass_nonneg (a:ZMod m) n]
    · intro n; by_cases hp : n.Prime
      · simp [w,hp]
      · simp only [w,if_neg hp,zero_div]; positivity [residueClass_nonneg (a:ZMod m) n]
  let d : ℝ := (m.totient:ℝ)⁻¹ * (-betaMoment 14 20+5*betaMoment 15 20-6*betaMoment 16 20)
  have hd : 0 < d := mul_pos (inv_pos.mpr (by exact_mod_cast m.totient.pos_of_neZero)) window_integral_pos
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hu : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_atTop_nhds_zero_nat, (eventually_gt_atTop 0).mono (by intro k hk;exact one_div_pos.mpr (show (0:ℝ)<(k:ℝ) by exact_mod_cast hk))⟩
  have hlim := (window_limit w hw hs (prime_abel ((ZMod.isUnit_iff_coprime a m).mpr ha))).comp hu
  have hhalf : d/2 < d := by linarith
  have hnear := hlim.eventually (lt_mem_nhds hhalf)
  refine ⟨(d/2)/(2*Real.log 3),by positivity,?_⟩
  filter_upwards [hnear,eventually_gt_atTop C] with k hlarge hk
  have hk0 : 0 < k := by omega
  have hkl : C < 2^k := hk.trans (Nat.lt_two_pow_self (n:=k))
  have hz := window_tsum_le_card (a:ZMod m) window (by norm_num : (0:ℝ)<2) window_le_two window_nonpos hk0 hkl
    (window_summable w hw hs (show 0 < 1/(k:ℝ) by positivity))
  have h' := le_trans (le_of_lt hlarge) hz
  change d/2 ≤ 2*Real.log 3/(2:ℝ)^k*_ at h'
  simp only [ZMod.natCast_eq_natCast_iff] at h'
  have hpow : 0 < (2:ℝ)^k := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hpow] at h'
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*Real.log 3)]
  linarith

end A399669
