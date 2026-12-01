import Mathlib

/-! # A finite upper bound for prime mass in a logarithmic window -/

namespace A399669

open ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- A positive contribution lies between the two exponential cutoffs.
In that range the weight of a single prime is at most the stated constant. -/
theorem window_tsum_le_card_general {m : ℕ} [NeZero m] (U V : ℕ) (hU : 2 ≤ U) (hV : 2 ≤ V) (a : ZMod m) (W : ℝ → ℝ) {D : ℝ}
    (hD : 0 < D) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, W x ≤ D)
    (hoff : ∀ x ∈ Set.Icc (0:ℝ) 1, x ∉ Set.Ioo (1/(V:ℝ)) (1/(U:ℝ)) → W x ≤ 0)
    {C k : ℕ} (hk : 0 < k) (hC : C < U^k)
    (hs : Summable (fun p : ℕ => (1/(k:ℝ)) *
      ((if p.Prime then residueClass a p else 0) / (p:ℝ)^(1+1/(k:ℝ))) *
      W ((p:ℝ)^(-(1/(k:ℝ)))))) :
    (∑' p : ℕ, (1/(k:ℝ)) *
      ((if p.Prime then residueClass a p else 0) / (p:ℝ)^(1+1/(k:ℝ))) *
      W ((p:ℝ)^(-(1/(k:ℝ))))) ≤ D*Real.log (V:ℝ)/(U:ℝ)^k *
      (((Finset.range (V^k+1)).filter (fun (p : ℕ) => p.Prime ∧ (p:ZMod m)=a ∧ C<p)).card : ℝ) := by
  classical
  have uR : (0:ℝ) < U := by exact_mod_cast (by omega : 0<U)
  have vR : (0:ℝ) < V := by exact_mod_cast (by omega : 0<V)
  have logV : 0 ≤ Real.log (V:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤V))
  let S := (Finset.range (V^k+1)).filter (fun (p : ℕ) => p.Prime ∧ (p:ZMod m)=a ∧ C<p)
  let d := D*Real.log (V:ℝ)/(U:ℝ)^k
  let g (p : ℕ) : ℝ := if p ∈ S then d else 0
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hg (p : ℕ) : 0 ≤ g p := by dsimp [g]; split <;> positivity
  have hsum : HasSum g (∑ p ∈ S, g p) :=
    hasSum_sum_of_ne_finset_zero fun p hp => by simp [g,hp]
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht : 0 < 1/(k:ℝ) := by positivity
  have endpoint (b : ℝ) (hb : 0 ≤ b) : (b^k)^(-(1/(k:ℝ))) = 1/b := by
    rw [← Real.rpow_natCast_mul hb, show (k:ℝ)*(-(1/(k:ℝ))) = -1 by field_simp,
      Real.rpow_neg_one, one_div]
  have bound (p : ℕ) : (1/(k:ℝ)) *
      ((if p.Prime then residueClass a p else 0) / (p:ℝ)^(1+1/(k:ℝ))) *
      W ((p:ℝ)^(-(1/(k:ℝ)))) ≤ g p := by
    by_cases hp : p.Prime
    swap
    · simpa [hp] using hg p
    by_cases ha : (p:ZMod m)=a
    swap
    · simpa [hp,residueClass,Set.indicator,ha] using hg p
    have heq : residueClass a p = Real.log (p:ℝ) := by
      simpa [residueClass,Set.indicator,ha] using vonMangoldt_apply_prime hp
    rw [if_pos hp,heq]
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp1
    let x := (p:ℝ)^(-(1/(k:ℝ)))
    have hx : x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Real.rpow_nonneg hp0.le _, Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)⟩
    by_cases hin : x ∈ Set.Ioo (1/(V:ℝ)) (1/(U:ℝ))
    swap
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hoff x hx hin)).trans (hg p)
    have h2 : (U:ℝ)^k < p :=
      (Real.rpow_lt_rpow_iff_of_neg hp0 (by positivity) (neg_lt_zero.mpr ht)).mp
        (by simpa only [endpoint (U:ℝ) uR.le] using hin.2)
    have h3 : (p:ℝ) < (V:ℝ)^k :=
      (Real.rpow_lt_rpow_iff_of_neg (by positivity) hp0 (neg_lt_zero.mpr ht)).mp
        (by simpa only [endpoint (V:ℝ) vR.le] using hin.1)
    have hpS : p ∈ S := by
      have hp2 : U^k < p := by exact_mod_cast h2
      have hp3 : p < V^k := by exact_mod_cast h3
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, ha, by omega⟩
    simp only [g,if_pos hpS]
    have hkl : 1/(k:ℝ)*Real.log (p:ℝ) ≤ Real.log (V:ℝ) := by
      have h := Real.log_le_log hp0 h3.le
      rw [Real.log_pow] at h
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hkR]
      linarith
    have hden : (U:ℝ)^k ≤ (p:ℝ)^(1+1/(k:ℝ)) :=
      h2.le.trans <| by
        conv_lhs => rw [← Real.rpow_one p]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    calc
      _ ≤ (1/(k:ℝ)) * (Real.log p/(p:ℝ)^(1+1/(k:ℝ))) * D :=
        mul_le_mul_of_nonneg_left (hW x hx) (by positivity)
      _ = ((1/(k:ℝ))*Real.log p)/(p:ℝ)^(1+1/(k:ℝ)) * D := by ring
      _ ≤ (Real.log (V:ℝ)/(U:ℝ)^k)*D := by
        apply mul_le_mul_of_nonneg_right _ hD.le
        exact (div_le_div_of_nonneg_right hkl (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = d := by dsimp [d]; ring
  calc
    _ ≤ ∑' p, g p := hs.tsum_le_tsum bound hsum.summable
    _ = ∑ p ∈ S, g p := hsum.tsum_eq
    _ = d*(S.card:ℝ) := by
      rw [Finset.sum_congr rfl (fun p hp => show g p = d by simp [g,hp])]
      simp [mul_comm]


/-- A positive contribution lies between the two exponential cutoffs.
In that range the weight of a single prime is at most the stated constant. -/
theorem window_tsum_le_card {m : ℕ} [NeZero m] (a : ZMod m) (W : ℝ → ℝ) {D : ℝ}
    (hD : 0 < D) (hW : ∀ x ∈ Set.Icc (0:ℝ) 1, W x ≤ D)
    (hoff : ∀ x ∈ Set.Icc (0:ℝ) 1, x ∉ Set.Ioo (1/3:ℝ) (1/2) → W x ≤ 0)
    {C k : ℕ} (hk : 0 < k) (hC : C < 2^k)
    (hs : Summable (fun p : ℕ => (1/(k:ℝ)) *
      ((if p.Prime then residueClass a p else 0) / (p:ℝ)^(1+1/(k:ℝ))) *
      W ((p:ℝ)^(-(1/(k:ℝ)))))) :
    (∑' p : ℕ, (1/(k:ℝ)) *
      ((if p.Prime then residueClass a p else 0) / (p:ℝ)^(1+1/(k:ℝ))) *
      W ((p:ℝ)^(-(1/(k:ℝ))))) ≤ D*Real.log 3/(2:ℝ)^k *
      (((Finset.range (3^k+1)).filter (fun (p : ℕ) => p.Prime ∧ (p:ZMod m)=a ∧ C<p)).card : ℝ) := by
  exact window_tsum_le_card_general 2 3 (by decide) (by decide) a W hD hW hoff hk hC hs

end A399669
