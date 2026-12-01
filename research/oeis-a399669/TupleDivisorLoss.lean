import EnergySelbergSeries

namespace A399669.TupleSieve
open Filter Finset Real Topology

/-- Loss from the primes dividing the discriminant of the tuple. -/
noncomputable def divisorLoss (D : ℕ) : ℝ := ∏p∈D.primeFactors,(1+4/(p:ℝ))

theorem one_le_divisorLoss (D : ℕ) : 1 ≤ divisorLoss D :=
  one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)

/-- A dimension-one Euler product is at most twice the harmonic sum up to Y^16:
the finite-product truncation retains at least half its mass. -/
private theorem small_product (Y : ℕ) (hY : 2≤Y) :
    (∏p∈Y.primesLE,(1+(p:ℝ)⁻¹)) ≤ 2*(1+16*log Y) := by
  let U := EnergySelberg.truncatedSubsets Y.primesLE (Y^16)
  let f (s : Finset ℕ) := ∏p∈s,p
  have primeU {s : Finset ℕ} (hs : s∈U) (p) (hp : p∈s) :=
    (Nat.mem_primesLE.1 (mem_powerset.1 (mem_filter.1 hs).1 hp)).2
  have hfac {s : Finset ℕ} (hs : s∈U) : (f s).primeFactors=s := Nat.primeFactors_prod (primeU hs)
  have hsub : U.image f ⊆ Icc 1 (Y^16) := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.1 hd
    exact mem_Icc.2 ⟨prod_pos fun p hp => (primeU hs p hp).pos,(mem_filter.1 hs).2⟩
  have hsum : (∑s∈U,∏p∈s,(p:ℝ)⁻¹) ≤ ∑d∈Icc 1 (Y^16),(d:ℝ)⁻¹ := by
    calc
      _ = ∑s∈U,((f s:ℕ):ℝ)⁻¹ := sum_congr rfl fun s _ => by simp [f,Nat.cast_prod,Finset.prod_inv_distrib]
      _ = ∑d∈U.image f,(d:ℝ)⁻¹ := (sum_image (f:=fun d:ℕ => (d:ℝ)⁻¹) (fun s hs t ht hst =>
        (hfac hs).symm.trans ((congrArg Nat.primeFactors hst).trans (hfac ht)))).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hhar := harmonic_le_one_add_log (Y^16)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_pow,Real.log_pow,
    Nat.cast_ofNat] at hhar
  have hu := EnergySelberg.half_product Y hY Y.primesLE (by rfl) (fun p => (p:ℝ)⁻¹)
    (fun p => by positivity) (fun p _ => by rw [←one_div];exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  linarith [hu.trans (hsum.trans hhar)]

private lemma large_product {N D k : ℕ} (hN : 2 ≤ log (N:ℝ)) (hD : 0<D) (hbound : D≤N^k) :
    ∏p∈D.primeFactors \ (⌊log (N:ℝ)⌋₊).primesLE,(1+4/(p:ℝ)) ≤ exp (4*k/log 2) := by
  let P := D.primeFactors \ (⌊log (N:ℝ)⌋₊).primesLE
  have hlog : 0<log (N:ℝ) := by linarith
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hmass : (P.card:ℝ)*log 2 ≤ (k:ℝ)*log N := by
    calc
      _ = ∑_p∈P,log (2:ℝ) := by simp
      _ ≤ ∑p∈P,log p := sum_le_sum fun p hp => log_le_log (by norm_num)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1).two_le)
      _ ≤ ∑p∈D.primeFactors,log p := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => log_natCast_nonneg p)
      _ = log ((∏p∈D.primeFactors,p:ℕ):ℝ) := by
        rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      _ ≤ log ((N:ℝ)^k) := by
        apply log_le_log
        · exact_mod_cast (prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) : 0 < ∏p∈D.primeFactors,p)
        · exact_mod_cast (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)).trans hbound
      _ = _ := log_pow ..
  have hbig {p : ℕ} (hp : p∈P) : log (N:ℝ) ≤ p := by
    obtain ⟨hpd,hpy⟩ := mem_sdiff.1 hp
    apply le_of_not_ge
    intro he
    exact hpy (Nat.mem_primesLE.2 ⟨Nat.le_floor he,Nat.prime_of_mem_primeFactors hpd⟩)
  calc
    _ ≤ ∏p∈P,exp (4/(p:ℝ)) := prod_le_prod (fun _ _ => by positivity) fun p _ => by
      linarith [Real.add_one_le_exp (4/(p:ℝ))]
    _ = exp (∑p∈P,4/(p:ℝ)) := (Real.exp_sum ..).symm
    _ ≤ exp ((P.card:ℝ)*(4/log N)) := exp_le_exp.2 (by
      simpa using sum_le_sum (s:=P) (f:=fun p : ℕ => 4/(p:ℝ)) (g:=fun _ => 4/log N)
        (fun _ hp => div_le_div_of_nonneg_left (by norm_num) hlog (hbig hp)))
    _ ≤ _ := exp_le_exp.2 (by
      rw [mul_div_assoc',div_le_div_iff₀ hlog h2]
      nlinarith)

/-- An explicit bound for every discriminant up to N^k once log N ≥ 2. -/
theorem divisorLoss_explicit {k N D : ℕ} (hN : 2≤log (N:ℝ)) (hD : 0<D) (hb : D≤N^k) :
    divisorLoss D ≤ (32^4*exp (4*k/log 2))*(1+log (log N))^4 := by
  let Y := ⌊log (N:ℝ)⌋₊
  have hY : 2≤Y := Nat.le_floor (by exact_mod_cast hN)
  have hlog : log (Y:ℝ) ≤ log (log N) := log_le_log (by exact_mod_cast (show 0<Y by omega))
    (Nat.floor_le (by linarith))
  let P := D.primeFactors \ Y.primesLE
  let Q := D.primeFactors ∩ Y.primesLE
  have hq : ∏p∈Q,(1+4/(p:ℝ)) ≤ (∏p∈Y.primesLE,(1+(p:ℝ)⁻¹))^4 := by
    rw [←prod_pow]
    apply (prod_le_prod_of_subset_of_one_le inter_subset_right (fun p (_ : p∈Q) => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans
    apply prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
    rw [div_eq_mul_inv]
    have hx : 0 ≤ (p:ℝ)⁻¹ := by positivity
    nlinarith [sq_nonneg ((p:ℝ)⁻¹),pow_nonneg hx 3,pow_nonneg hx 4]
  have hp : (∏p∈Q,(1+4/(p:ℝ))) ≤ (32*(1+log (log N)))^4 := by
    apply hq.trans (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) ?_ 4)
    exact (small_product Y hY).trans (by linarith)
  have hsplit : (∏p∈P,(1+4/(p:ℝ)))*(∏p∈Q,(1+4/(p:ℝ)))=divisorLoss D := by
    have he : D.primeFactors \ Q=P := by ext x;simp [P,Q]
    rw [←he,prod_sdiff (show Q⊆D.primeFactors from inter_subset_left)]
    rfl
  rw [←hsplit]
  apply (mul_le_mul (large_product hN hD hb) hp (prod_nonneg fun _ _ => by positivity) (exp_pos _).le).trans_eq
  ring

theorem divisorLoss_polyloglog (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0<D → D≤N^k →
      divisorLoss D ≤ C*(1+log (log N))^4 := by
  refine ⟨32^4*exp (4*k/log 2),by positivity,?_⟩
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2] with N hN D hD hb
  exact divisorLoss_explicit hN hD hb

/-- For discriminants of size at most N^k the dimension-four local loss is
uniformly below every positive power of log N, with eventual constant one. -/
theorem divisorLoss_log_rpow (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0<D → D≤N^k → divisorLoss D ≤ (log N)^ε := by
  obtain ⟨C,hC,hbound⟩ := divisorLoss_polyloglog k
  have hlim := (isLittleO_log_rpow_rpow_atTop 4 hε).tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hz := hlim.const_mul (16*C)
  rw [mul_zero] at hz
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hbound,hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 0] with N hb hh hlog hN D hD hd
  change 1 ≤ log (log (N:ℝ)) at hlog
  change 0<log (N:ℝ) at hN
  change 16*C*((log (log N))^(4:ℝ)/(log N)^ε)<1 at hh
  norm_num only [Real.rpow_ofNat] at hh
  apply (hb D hD hd).trans
  have hq := pow_le_pow_left₀ (show 0≤1+log (log N) by linarith) (show 1+log (log N)≤2*log (log N) by linarith) 4
  rw [mul_pow] at hq
  have hr : 0<(log (N:ℝ))^ε := Real.rpow_pos_of_pos hN _
  have hh' : 16*C*(log (log N))^4 < (log N)^ε := by
    apply (div_lt_one hr).1
    simpa [mul_div_assoc,Real.rpow_natCast] using hh
  nlinarith [mul_le_mul_of_nonneg_left hq hC.le]

end A399669.TupleSieve
#print axioms A399669.TupleSieve.divisorLoss_polyloglog
#print axioms A399669.TupleSieve.divisorLoss_log_rpow
