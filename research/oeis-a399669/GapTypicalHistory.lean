import GapTypical

namespace A399669
open Filter Finset Real Topology

/-- The greatest history length used among indices up to X. -/
def historyEnvelope (H : ℕ → ℕ) (X : ℕ) := (range (X+1)).sup H

theorem historyEnvelope_sublog (H : ℕ → ℕ)
    (hH : Tendsto (fun n : ℕ => (H n:ℝ)/log n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (historyEnvelope H X:ℝ)/log X) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun X => lt_of_lt_of_le hb (div_nonneg (by positivity) (log_natCast_nonneg X))
  intro b hb
  have hb2 : 0<b/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hH.eventually (gt_mem_nhds hb2))
  let C := historyEnvelope H (max 2 N)
  have ht := (tendsto_const_nhds (x:=(C:ℝ))).div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually (gt_mem_nhds hb2),eventually_ge_atTop (2:ℕ)] with X hC hX
  have hx : 0<log (X:ℝ) := log_pos (by exact_mod_cast (show 1<X by omega))
  have he : (historyEnvelope H X:ℝ) ≤ b/2*log X := by
    apply Nat.le_floor_iff (by positivity) |>.1
    apply Finset.sup_le
    intro n hn
    apply Nat.le_floor
    by_cases hn' : n ≤ max 2 N
    · have hsmall : H n ≤ C := Finset.le_sup (f:=H) (Finset.mem_range.2 (Nat.lt_succ_of_le hn'))
      exact (Nat.cast_le.2 hsmall).trans ((div_lt_iff₀ hx).1 hC).le
    · have hlog : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
      have hpoint := (div_lt_iff₀ hlog).1 (hN n (by omega))
      have hmono : log (n:ℝ) ≤ log (X:ℝ) := log_le_log (by exact_mod_cast (show 0<n by omega))
        (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
      exact hpoint.le.trans (mul_le_mul_of_nonneg_left hmono hb2.le)
  exact ((div_le_iff₀ hx).2 he).trans_lt (by linarith)

private theorem history_le_envelope (m a : ℕ) (H : ℕ → ℕ) {X n : ℕ} (hn : n∈typicalIndices m a X) :
    H n ≤ historyEnvelope H X := Finset.le_sup (f:=H) (mem_filter.1 hn).1

/-- For an arbitrary sublogarithmic history indexed by n itself, the deficit
exceeds ε n/log² n only on a density-zero subset of every fixed progression. -/
theorem pointwise_history_loss (m a : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun n : ℕ => (H n:ℝ)/log n) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℕ => ((lossExceptions m a X H (fun n => ε*n/(log n)^2)).card:ℝ)/X)
      atTop (𝓝 0) :=
  loss_exceptions_local m a hm (historyEnvelope H) (historyEnvelope_sublog H hH) (fun _ => H)
    (fun _ _ => history_le_envelope m a H) ε hε

theorem pointwise_history_transfer (m a : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun n : ℕ => (H n:ℝ)/log n) atTop (𝓝 0)) (F : ℕ → ℝ)
    (hF : Tendsto (fun X : ℕ => ((lowerExceptions m a X (fun n => (ordinarySummands n).card) F).card:ℝ)/X)
      atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun X : ℕ => ((lowerExceptions m a X (fun n => (newAcross (H n) n).card)
      (fun n => F n-ε*n/(log n)^2)).card:ℝ)/X) atTop (𝓝 0) :=
  transfer_ordinary_lower m a hm (historyEnvelope H) (historyEnvelope_sublog H hH) (fun _ => H)
    (fun _ _ => history_le_envelope m a H) F hF ε hε

/-- For the exact A399669 predicates, every almost-all ordinary Goldbach
lower bound at the natural scale carries over with an arbitrary epsilon loss. -/
theorem source_typical_transfer (m a : ℕ) (hm : 0 < m) (C ε : ℝ) (hε : 0<ε)
    (hC : Tendsto (fun X : ℕ => ((lowerExceptions m a X (fun n => (ordinarySummands n).card)
      (fun n => C*n/(log n)^2)).card:ℝ)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((lowerExceptions m a X (fun n =>
      ((range (2*n)).filter fun p => p.Prime ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime).card)
      (fun n => (C-ε)*n/(log n)^2)).card:ℝ)/X) atTop (𝓝 0) := by
  have h1 : Tendsto (fun X : ℕ => ((1:ℕ):ℝ)/log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa [newAcross_one,counts,sub_mul,sub_div] using
    pointwise_history_transfer m a hm (fun _ => 1) h1 (fun n => C*n/(log n)^2) hC ε hε

end A399669
#print axioms A399669.pointwise_history_loss
#print axioms A399669.pointwise_history_transfer
#print axioms A399669.source_typical_transfer
