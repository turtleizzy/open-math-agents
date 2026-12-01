import PrimeAbel
import ScaledAbelWindow
import WindowCounts

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Complex LSeries

namespace A399669

/-! # Prime growth in an arbitrary multiplicative window -/

theorem prime_growth_general (D m a C : ℕ) (hD : 2 ≤ D) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*(D:ℝ)^k ≤
      (((Finset.range ((2*D)^k+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD m] ∧ C < p)).card : ℝ) := by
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
  let d : ℝ := (m.totient:ℝ)⁻¹ * scaledMass D
  have hd : 0 < d := mul_pos (inv_pos.mpr (by exact_mod_cast m.totient.pos_of_neZero)) (scaledMass_pos D (by omega))
  let V := 2*D
  have hV : 2 ≤ V := by dsimp [V]; omega
  have hlog : 0 < Real.log (V:ℝ) := Real.log_pos (by exact_mod_cast (show 1<V by omega))
  have hu : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_atTop_nhds_zero_nat, (eventually_gt_atTop 0).mono (by intro k hk; exact one_div_pos.mpr (show (0:ℝ)<(k:ℝ) by exact_mod_cast hk))⟩
  have hlim := (scaled_window_limit w hw hs (prime_abel ((ZMod.isUnit_iff_coprime a m).mpr ha)) D).comp hu
  have hnear := hlim.eventually (lt_mem_nhds (show d/2 < d by linarith))
  refine ⟨(d/2)/Real.log V, by positivity, ?_⟩
  filter_upwards [hnear,eventually_gt_atTop C] with k hlarge hk
  have hk0 : 0<k := by omega
  have hkl : C<D^k := (hk.trans (Nat.lt_two_pow_self (n:=k))).trans_le (Nat.pow_le_pow_left hD k)
  have hoff : ∀ x ∈ Set.Icc (0:ℝ) 1, x ∉ Set.Ioo (1/(V:ℝ)) (1/(D:ℝ)) → scaledWindow D x ≤ 0 := by
    simpa [V] using scaled_window_nonpos D (by omega)
  have hz := window_tsum_le_card_general D V hD hV (a:ZMod m) (scaledWindow D) zero_lt_one
    (scaled_window_le_one D (by omega)) hoff hk0 hkl
    (scaled_window_summable w hw hs (show 0<1/(k:ℝ) by positivity) D)
  have h' := le_trans (le_of_lt hlarge) hz
  change d/2 ≤ 1*Real.log V/(D:ℝ)^k*_ at h'
  simp only [one_mul, ZMod.natCast_eq_natCast_iff] at h'
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hp : 0<(D:ℝ)^k := pow_pos hDpos k
  rw [div_mul_eq_mul_div, le_div_iff₀ hp] at h'
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog]
  linarith

end A399669
