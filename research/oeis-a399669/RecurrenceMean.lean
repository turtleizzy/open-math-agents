import RecurrenceMeanWeights

namespace A399669
open Filter Topology Real Finset
open RecurrenceMean

private lemma triangle_count_by_first (N : ℕ) :
    (pairTriangle 1 0 0 N).card = ∑p∈N.primesLE,(N-p).primesLE.card := by
  rw [←Finset.card_sigma]
  apply Finset.card_bij (i:=fun z _ => ⟨z.1,z.2⟩)
  · rintro ⟨p,q⟩ hz
    obtain ⟨hp,_,hq,_,hle⟩ := PairGrid.mem_pairTriangle.1 hz
    exact mem_sigma.2 ⟨Nat.mem_primesLE.2 ⟨show p≤N by omega,hp⟩,Nat.mem_primesLE.2 ⟨show q≤N-p by omega,hq⟩⟩
  · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ he
    simpa using he
  · rintro ⟨p,q⟩ hz
    obtain ⟨hp,hq⟩ := mem_sigma.1 hz
    obtain ⟨hpN,hp'⟩ := Nat.mem_primesLE.1 hp
    obtain ⟨hqN,hq'⟩ := Nat.mem_primesLE.1 hq
    change p≤N at hpN
    change q≤N-p at hqN
    exact ⟨(p,q),PairGrid.mem_pairTriangle.2 ⟨hp',Nat.modEq_one ..,hq',Nat.modEq_one ..,by omega⟩,rfl⟩

private noncomputable def fullSpanSum (N : ℕ) : ℝ := ∑p∈N.primesLE,(primeSpan (N-p):ℝ)

private theorem full_span_asymptotic :
    Tendsto (fun N : ℕ => fullSpanSum N*log N/N^2) atTop (𝓝 (1/2)) := by
  have hpairs : Tendsto (fun N : ℕ => ((pairTriangle 1 0 0 N).card:ℝ)*(log N/N)^2) atTop (𝓝 (1/2)) := by
    simpa using PairGrid.triangle_cutoff 1 0 0 (by decide) (by decide) (by decide)
  have herror : Tendsto (fun N : ℕ => (fullSpanSum N-((pairTriangle 1 0 0 N).card:ℝ)*log N)*log N/N^2)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [span_uniform (ε/3) (by positivity),
      primeCounting_asymptotic.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
      eventually_ge_atTop (2:ℕ)] with N he hcount hN
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hlog := log_natCast_nonneg N
    have hsum : |fullSpanSum N-((pairTriangle 1 0 0 N).card:ℝ)*log N| ≤ (N.primesLE.card:ℝ)*(ε/3*N) := by
      rw [fullSpanSum,triangle_count_by_first,Nat.cast_sum,sum_mul,←sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      simpa using sum_le_sum (s:=N.primesLE) (f:=fun p => |(primeSpan (N-p):ℝ)-((N-p).primesLE.card:ℝ)*log N|)
        (g:=fun _ => ε/3*N) (fun p _ => he (N-p) (Nat.sub_le ..))
    rw [Real.dist_eq,sub_zero,abs_div,abs_mul,abs_of_nonneg hlog,abs_of_nonneg (sq_nonneg (N:ℝ))]
    change (N.primesLE.card:ℝ)*log N/N<2 at hcount
    calc
      _ ≤ ((N.primesLE.card:ℝ)*(ε/3*N))*log N/N^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hlog) (sq_nonneg _)
      _ = ((N.primesLE.card:ℝ)*log N/N)*(ε/3) := by field_simp
      _ < ε := by nlinarith [mul_lt_mul_of_pos_right hcount hε]
  have ht := herror.add hpairs
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  field_simp
  ring

/-- The pooled span of odd prime recurrences, at an arbitrary integer cutoff. -/
theorem odd_prime_span_asymptotic :
    Tendsto (fun N : ℕ => (∑ p∈N.primesLE with 2<p,(primeSpan (N-p):ℝ))*log N/N^2)
      atTop (𝓝 (1/2)) := by
  have hsmall : Tendsto (fun N : ℕ => (primeSpan (N-2):ℝ)*log N/N^2) atTop (𝓝 0) := by
    have hlog : Tendsto (fun N : ℕ => log N/N) atTop (𝓝 0) := by
      simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
        (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply squeeze_zero' (Eventually.of_forall fun N => div_nonneg (mul_nonneg (by positivity)
      (log_natCast_nonneg N)) (sq_nonneg _)) _ hlog
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      calc
        _ ≤ (N:ℝ)*log N/N^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show (primeSpan (N-2):ℝ)≤N by exact_mod_cast (primeSpan_le _).trans (Nat.sub_le ..))
          (log_natCast_nonneg N)) (sq_nonneg _)
        _ = log N/N := by field_simp
  have ht := full_span_asymptotic.sub hsmall
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  have he : (N.primesLE.filter fun p => ¬2<p)={2} := by
    ext p
    rw [mem_filter,Nat.mem_primesLE,mem_singleton]
    exact ⟨fun h => by have := h.1.2.two_le;omega,fun heq => by subst p;exact ⟨⟨hN,Nat.prime_two⟩,by decide⟩⟩
  have hs := Finset.sum_filter_add_sum_filter_not N.primesLE (fun p => 2<p) (fun p => (primeSpan (N-p):ℝ))
  rw [he,sum_singleton] at hs
  change fullSpanSum N*log N/N^2-_*_/_=_
  unfold fullSpanSum
  rw [←hs]
  ring

/-- At the exact A399669 index cutoff, the span sum weighted by log X/X²
converges to 2. -/
theorem primeSpan_pooled_asymptotic :
    Tendsto (fun X : ℕ => (∑p∈(2*X+2).primesLE with 2<p,(primeSpan (2*X+2-p):ℝ))*log X/X^2)
      atTop (𝓝 2) := by
  let N (X : ℕ) := 2*X+2
  have ht : Tendsto N atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun X hx => by dsimp [N];omega
  have hratio : Tendsto (fun X : ℕ => (N X:ℝ)/X) atTop (𝓝 2) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add 2
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    change 2+2/(X:ℝ)=(N X:ℝ)/X
    dsimp [N];push_cast;field_simp [show (X:ℝ)≠0 by exact_mod_cast hx.ne']
  have hz := (hratio.log (by norm_num)).div_atTop (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hh := (hz.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at hh
  have hlog : Tendsto (fun X : ℕ => log X/log (N X)) atTop (𝓝 1) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
    have hN1 : 1<(N X:ℝ) := by exact_mod_cast (show 1<N X by dsimp [N];omega)
    have hx1 : 1<(X:ℝ) := by exact_mod_cast hx
    change (1+log ((N X:ℝ)/X)/log X)⁻¹=log X/log (N X)
    rw [log_div (by positivity) (by positivity)]
    field_simp [(log_pos hx1).ne',(log_pos hN1).ne']
    ring
  have h := ((odd_prime_span_asymptotic.comp ht).mul (hratio.pow 2)).mul hlog
  convert h.congr' ?_ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
  have hn : 1<(N X:ℝ) := by exact_mod_cast (show 1<N X by dsimp [N];omega)
  change (∑p∈(N X).primesLE with 2<p,(primeSpan (N X-p):ℝ))*log (N X)/(N X:ℝ)^2*
    ((N X:ℝ)/X)^2*(log X/log (N X))=_
  have hN0 : (N X:ℝ) ≠ 0 := by linarith
  have hX0 : (X:ℝ) ≠ 0 := by exact_mod_cast (show X≠0 by omega)
  have cancel (A B C D E : ℝ) (hB : B≠0) (hC : C≠0) (hD : D≠0) :
      A*B/C^2*(C/D)^2*(E/B) = A*E/D^2 := by field_simp
  exact cancel _ _ _ _ _ (log_pos hn).ne' hN0 hX0

end A399669
#print axioms A399669.odd_prime_span_asymptotic
#print axioms A399669.primeSpan_pooled_asymptotic
