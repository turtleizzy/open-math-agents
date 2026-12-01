import MoebiusDilation

namespace OMA.GoldbachMainTerm.Dilation

open Filter Finset
open scoped Topology

private theorem band_mass (N j : ℕ) : ∑ d ∈ band N j, 1/(d:ℝ) ≤ 1 := by
  let U := N/2^j
  have hdiv : N/2^(j+1)=U/2 := by dsimp [U]; rw [Nat.div_div_eq_div_mul, pow_succ]
  change ∑ d ∈ Ioc (N/2^(j+1)) U, 1/(d:ℝ) ≤ _
  rw [hdiv]
  calc
    _ ≤ ∑ _ ∈ Ioc (U/2) U, 1/((U/2:ℕ)+1:ℝ) := by
      apply sum_le_sum; intro d hd
      have hl := (mem_Ioc.mp hd).1
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show U/2+1 ≤ d by omega)
    _ = ((U-U/2:ℕ):ℝ)/((U/2:ℕ)+1:ℝ) := by simp [Nat.card_Ioc, div_eq_mul_inv]
    _ ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (show U-U/2 ≤ U/2+1 by exact (fun (x : ℕ) => (show x-x/2 ≤ x/2+1 by omega)) U)

private theorem band_sum_eq (f : ℕ → ℝ) (N : ℕ) :
    (∑' j, ∑ d ∈ band N j, f d) = ∑ d ∈ Ioc 0 N, f d := by
  have hlo (j : ℕ) : N/2^(j+1) ≤ N/2^j := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  have hpart (k : ℕ) : ∑ j ∈ range k, ∑ d ∈ band N j, f d = ∑ d ∈ Ioc (N/2^k) N, f d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, add_comm]
      exact sum_Ioc_consecutive f (hlo k) (Nat.div_le_self _ _)
  have hz (j : ℕ) (hj : N≤j) : N/2^j=0 := Nat.div_eq_of_lt (hj.trans_lt j.lt_two_pow_self)
  rw [tsum_eq_sum (s:=range N), hpart, hz N le_rfl]
  intro j hj
  have hj' : N≤j := by simpa using hj
  simp [band, hz j hj', hz (j+1) (by omega)]

/-- The dilation kernel vanishes against any harmonic sequence having
vanishing prefix sums when its dyadic envelope is summable and the two
components on bounded intervals are monotone. -/
theorem convolution_tends_zero
    (a : ℕ → ℝ) (ha : Tendsto (fun i => ∑ j ∈ range i, a j) atTop (𝓝 0))
    (hab : ∀ d : ℕ, |a d| ≤ 1/(d:ℝ)) (F G : ℝ → ℝ)
    (hF : MonotoneOn F (Set.Ici 1)) (hG : MonotoneOn G (Set.Ici 1))
    (hF0 : ∀ y, 1≤y → 0≤F y) (hG0 : ∀ y, 1≤y → 0≤G y)
    (C B : ℝ) (hB : 0 ≤ B)
    (herr : ∀ y, 1≤y → |F y-G y-C| ≤ B/(1+Real.log y)^2) :
    Tendsto (fun N : ℕ => ∑ d ∈ Ioc 0 N, a d*(F ((N:ℝ)/d)-G ((N:ℝ)/d)-C)) atTop (𝓝 0) := by
  let b := Real.log 2
  have hb : 0<b := Real.log_pos (by norm_num)
  have hb1 : b≤1 := by dsimp [b]; linarith [Real.log_two_lt_d9]
  let U (j : ℕ) := (B/b^2)*(1/((j:ℝ)+1)^2)
  have hsum : Summable U := by
    have h' := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
    simpa [U] using h'.mul_left (B/b^2)
  let Q (N j : ℕ) := ∑ d ∈ band N j, a d*(F ((N:ℝ)/d)-G ((N:ℝ)/d)-C)
  have hQ (j : ℕ) : Tendsto (fun N => Q N j) atTop (𝓝 0) := by
    have hf := monotone_band_limit ha F hF hF0 j
    have hg := monotone_band_limit ha G hG hG0 j
    have hu := monotone_band_limit ha (fun _ => 1) (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le_one) j
    simpa [Q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] using (hf.sub hg).sub (hu.mul_const C)
  have hbound (N j : ℕ) : ‖Q N j‖ ≤ U j := by
    have hU : 0≤U j := by dsimp [U]; positivity
    rw [Real.norm_eq_abs]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ d ∈ band N j, (1/(d:ℝ))*U j := by
        apply sum_le_sum; intro d hd
        obtain ⟨hlo,_⟩ := band_pow_bounds hd
        have h1r : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
        have hL := Real.log_le_log (lt_of_lt_of_le (by norm_num) h1r) hlo
        rw [Real.log_pow] at hL
        change (j:ℝ)*b ≤ Real.log ((N:ℝ)/d) at hL
        have hLB : b*((j:ℝ)+1) ≤ 1+Real.log ((N:ℝ)/d) := by linarith
        have hLBp : 0<b*((j:ℝ)+1) := by positivity
        have hE : B/(1+Real.log ((N:ℝ)/d))^2 ≤ U j := calc
          _ ≤ B/(b*((j:ℝ)+1))^2 := by gcongr
          _ = _ := by dsimp [U]; rw [mul_pow]; ring_nf; field_simp
        rw [abs_mul]
        exact mul_le_mul (hab d) ((herr _ (h1r.trans hlo)).trans hE) (abs_nonneg _) (by positivity)
      _ = (∑ d ∈ band N j, 1/(d:ℝ))*U j := (sum_mul ..).symm
      _ ≤ U j := by simpa using mul_le_mul_of_nonneg_right (band_mass N j) hU
  have h := tendsto_tsum_of_dominated_convergence hsum hQ (Eventually.of_forall hbound)
  simpa only [Q, band_sum_eq, tsum_zero] using h

#print axioms convolution_tends_zero

end OMA.GoldbachMainTerm.Dilation
