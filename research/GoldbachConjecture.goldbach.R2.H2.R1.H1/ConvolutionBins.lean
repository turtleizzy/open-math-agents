import ConvolutionEuler

namespace OMA.GoldbachMainTerm

/-- One table interval [l,u) supplies the loss bound at every r with ⌊D/r⌋
in that interval. The factor min(u,U) and the logarithm U/l use the real ratios. -/
theorem local_lower_of_bin {b D U r l u : ℕ} (hD : 0 < D) (hDU : D ≤ U)
    (hr : 0 < r) (hl : 0 < l) (hlo : l ≤ D/r) (hhi : D/r < u)
    {α c E f a : ℝ} (hα : 0 ≤ α)
    (hf : f ≤ mainTerm b (D/r)) (ha : coefficientSum b (D/r) ≤ a)
    (hbound : max 0 (c-f+max 0 a * Real.log ((U:ℝ)/l)) * (min u U : ℕ)^α ≤ E) :
    c - E * ((r:ℝ)/D)^α ≤ mainTerm b (D/r) - Real.log r * coefficientSum b (D/r) := by
  have hdp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hrp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hlp : 0 < (l:ℝ) := by exact_mod_cast hl
  have hx : 0 < (D:ℝ)/r := div_pos hdp hrp
  have hrl : r*l ≤ U := by
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le hr).mp hlo).trans hDU
  have hlog : Real.log r ≤ Real.log ((U:ℝ)/l) := Real.log_le_log hrp
    ((le_div_iff₀ hlp).mpr (by exact_mod_cast hrl))
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hprod : Real.log r * coefficientSum b (D/r) ≤ max 0 a * Real.log ((U:ℝ)/l) :=
    (mul_le_mul_of_nonneg_left (ha.trans (le_max_right ..)) hlr).trans
      (by simpa only [mul_comm (Real.log r)] using mul_le_mul_of_nonneg_left hlog (le_max_left (0:ℝ) a))
  have hxr : (D:ℝ)/r ≤ ((min u U : ℕ):ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · apply le_of_lt
      apply (div_lt_iff₀ hrp).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul hr).mp hhi
    · have h1r : (1:ℝ) ≤ r := by exact_mod_cast hr
      calc
        _ ≤ (D:ℝ)/1 := div_le_div_of_nonneg_left hdp.le (by norm_num) h1r
        _ ≤ _ := by simpa using (show (D:ℝ) ≤ U by exact_mod_cast hDU)
  let B := max 0 (c-f+max 0 a * Real.log ((U:ℝ)/l))
  have hBw : B * ((D:ℝ)/r)^α ≤ E :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxr hα) (le_max_left ..)).trans hbound
  have hB : B ≤ E * ((r:ℝ)/D)^α := by
    rw [show (r:ℝ)/D = ((D:ℝ)/r)⁻¹ by simp,
      Real.inv_rpow hx.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hBw
  have hm : c-f+max 0 a * Real.log ((U:ℝ)/l) ≤ B := le_max_right ..
  linarith only [hm,hB,hprod,hf]

/-- Finite-bin version of the normalized inequality. Its hypotheses concern the
base modulus and finitely many integer arguments. The two products appearing
in the conclusion are the mass and normalized moment factors used by the verifier. -/
theorem mainTerm_lower_of_bins {b n D L U : ℕ} (hn : n ≠ 0) (hb : b ∣ n)
    (h5 : ∀ p ∈ extraPrimes b n, 5 ≤ p)
    (hL : 0 < L) (hLD : L ≤ D) (hDU : D ≤ U) {E c f₀ : ℝ}
    (hE : 0 ≤ E) (hcE : c ≤ E) (hf : f₀ ≤ mainTerm b D)
    (hbins : ∀ k : ℕ, 0 < k → k ≤ U → ∃ (l u : ℕ) (f a : ℝ),
      0 < l ∧ l ≤ k ∧ k < u ∧ f ≤ mainTerm b k ∧ coefficientSum b k ≤ a ∧
      max 0 (c-f+max 0 a * Real.log ((U:ℝ)/l)) * (min u U : ℕ)^(11/20:ℝ) ≤ E) :
    let H := ∏ p ∈ extraPrimes b n, ((p:ℝ)-1)/((p:ℝ)-2)
    let J := ∏ p ∈ extraPrimes b n, ((p:ℝ)-2)/((p:ℝ)-1-(p:ℝ)^(11/20:ℝ))
    c + min 0 (f₀-c) - E / (L : ℝ)^(11/20:ℝ) * (J-1/H) ≤ mainTerm n D/H := by
  have hlocal (r : ℕ) (hr : 2 ≤ r) (hrD : r ≤ D) :
      c-E*((r:ℝ)/D)^(11/20:ℝ) ≤ mainTerm b (D/r) - Real.log r*coefficientSum b (D/r) := by
    have hrp : 0 < r := by omega
    obtain ⟨l,u,f,a,hl,hlo,hhi,hf',ha,hbound⟩ := hbins (D/r)
      (Nat.div_pos hrD hrp) ((Nat.div_le_self D r).trans hDU)
    exact local_lower_of_bin (hL.trans_le hLD) hDU hrp hl hlo hhi (by norm_num) hf' ha hbound
  have h := mainTerm_euler_lower hn hb h5 hL hLD hE hcE hf hlocal
  let P := extraPrimes b n
  have H : (∏ p ∈ P, (1-(p.totient:ℝ)⁻¹)⁻¹) = ∏ p ∈ P, ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := ((extraPrimes_mem hn).mp hp).1
    have hlarge : (5:ℝ) ≤ p := by exact_mod_cast h5 p hp
    rw [Nat.totient_prime hp',Nat.cast_sub hp'.one_le,Nat.cast_one]
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    rw [← one_div ((p:ℝ)-1), one_sub_div hp1, inv_div]
    ring_nf
  have J : (∏ p ∈ P, (1-(p:ℝ)^(11/20:ℝ)/p.totient)⁻¹) /
      (∏ p ∈ P, (1-(p.totient:ℝ)⁻¹)⁻¹) =
      ∏ p ∈ P, ((p:ℝ)-2)/((p:ℝ)-1-(p:ℝ)^(11/20:ℝ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := ((extraPrimes_mem hn).mp hp).1
    have hlarge : (5:ℝ) ≤ p := by exact_mod_cast h5 p hp
    rw [Nat.totient_prime hp',Nat.cast_sub hp'.one_le,Nat.cast_one] at *
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    rw [inv_div_inv, ← one_div ((p:ℝ)-1), one_sub_div hp1, one_sub_div hp1,
      div_div_div_cancel_right₀ hp1]
    ring_nf
  dsimp only at h ⊢
  change _ ≤ mainTerm n D / (∏ p ∈ P, ((p:ℝ)-1)/((p:ℝ)-2))
  rw [J,H] at h
  exact h

end OMA.GoldbachMainTerm
