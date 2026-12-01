import GoldbachTupleBounds

namespace A399669.TupleSieve
open Finset Filter Real Topology

private lemma loglog_loss_negligible (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => (1+log (log (evenSum n)))^4/(log (evenSum n))^ε) atTop (𝓝 0) := by
  have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp evenSum_tendsto
  have hL := tendsto_log_atTop.comp hN
  have hl := (isLittleO_log_rpow_rpow_atTop 4 hε).tendsto_div_nhds_zero.comp hL
  have hh := hl.const_mul 16
  rw [mul_zero] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [hL.eventually_ge_atTop 1] with n hn
    change 1≤log (evenSum n:ℝ) at hn
    positivity
  · filter_upwards [(tendsto_log_atTop.comp hL).eventually_ge_atTop 1,hL.eventually_gt_atTop 0] with n hn hp
    change 1≤log (log (evenSum n)) at hn
    change 0<log (evenSum n:ℝ) at hp
    change _ ≤ 16*((log (log (evenSum n)))^(4:ℝ)/(log (evenSum n))^ε)
    rw [Real.rpow_ofNat,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
    calc
      _ ≤ (2*log (log (evenSum n)))^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = _ := by ring

/-- A pointwise estimate, including exceptional indices of zero-density
estimates. The history may vary with n below the stated scale. -/
theorem all_indices_history_loss (H : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in atTop,4*H n<evenSum n)
    (hH : Tendsto (fun n : ℕ => (H n:ℝ)*(1+log (log (evenSum n)))^4/log (evenSum n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (removedSummands (H n) n:ℝ)*(log (evenSum n))^2/(evenSum n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := source_triple_loss
  have hh := hH.const_mul C
  rw [mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hh
  filter_upwards [hr,h,eventually_ge_atTop (2:ℕ)] with n he hl hn
  let E := evenSum n
  have hE : 1<(E:ℝ) := by exact_mod_cast (show 1<E by dsimp [E,evenSum];omega)
  have hlog := log_pos hE
  change _ ≤ C*((H n:ℝ)*(1+log (log (E:ℝ)))^4/log E)
  calc
    _ ≤ (H n*(C*(1+log (log (E:ℝ)))^4*E/(log E)^3))*(log E)^2/E := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg E)
      exact mul_le_mul_of_nonneg_right (hl (H n) he) (sq_nonneg _)
    _ = _ := by field_simp [hlog.ne',show (E:ℝ)≠0 by linarith]

/-- For each fixed history, the ordered count differs from the ordinary
Goldbach count by o(E/log²E) at every index, where E=2n+2. -/
theorem fixed_history_loss (H : ℕ) :
    Tendsto (fun n : ℕ => (removedSummands H n:ℝ)*(log (evenSum n))^2/(evenSum n)) atTop (𝓝 0) := by
  apply all_indices_history_loss (fun _ => H) (evenSum_tendsto.eventually_gt_atTop (4*H))
  have hh := (loglog_loss_negligible 1 zero_lt_one).const_mul (H:ℝ)
  simpa only [Real.rpow_one,mul_zero,←mul_div_assoc] using hh

/-- For any positive epsilon and at every sufficiently large individual
index, E/log(E)^(4-epsilon) ordinary ordered representations suffice to
give a new prime in the literal A399669 predicate. -/
theorem source_witness_log_power (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (evenSum n:ℝ)/(log (evenSum n))^(4-ε) ≤ ((ordinarySummands n).card:ℝ) →
      ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime := by
  obtain ⟨C,hC,h⟩ := source_witness_from_ordinary
  have hl := (loglog_loss_negligible ε hε).const_mul C
  rw [mul_zero] at hl
  filter_upwards [h,hl.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2:ℕ)] with n hw he hn hc
  let E := evenSum n
  have hE : 1<(E:ℝ) := by exact_mod_cast (show 1<E by dsimp [E,evenSum];omega)
  have hL := log_pos hE
  have hp := Real.rpow_pos_of_pos hL ε
  change C*((1+log (log (E:ℝ)))^4/(log E)^ε)<1 at he
  rw [←mul_div_assoc,div_lt_one hp] at he
  apply hw
  apply lt_of_lt_of_le _ hc
  change C*(1+log (log (E:ℝ)))^4*E/(log E)^4 < E/(log E)^(4-ε)
  rw [Real.rpow_sub hL,Real.rpow_ofNat,div_div_eq_mul_div]
  apply div_lt_div_of_pos_right _ (pow_pos hL 4)
  simpa [mul_comm] using mul_lt_mul_of_pos_right he (by linarith : 0<(E:ℝ))

end A399669.TupleSieve
#print axioms A399669.TupleSieve.all_indices_history_loss
#print axioms A399669.TupleSieve.fixed_history_loss
#print axioms A399669.TupleSieve.source_witness_log_power
