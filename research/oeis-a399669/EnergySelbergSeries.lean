import EnergySelbergEuler

namespace A399669.EnergySelberg
open Finset Real Filter

/-- The squarefree subset products of the selected primes, truncated at R. -/
def truncatedSubsets (P : Finset ℕ) (R : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun s => (∏ p∈s,p) ≤ R

private lemma log_moment (P : Finset ℕ) (w L : ℕ → ℝ)
    (hw : ∀ p, 0≤w p) (hL : ∀ p, 0≤L p) :
    (∑ s∈P.powerset,(∏p∈s,w p)*(∑p∈s,L p)) ≤
      (∏p∈P,(1+w p))*(∑p∈P,w p*L p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    let A := ∑ s∈P.powerset,(∏q∈s,w q)*(∑q∈s,L q)
    let T := ∏q∈P,(1+w q)
    let E := ∑q∈P,w q*L q
    have ht : 0≤T := prod_nonneg fun q _ => by linarith [hw q]
    have hrest : (∑ s∈P.powerset,(∏q∈insert p s,w q)*(∑q∈insert p s,L q))=
        w p*L p*T+w p*A := by
      dsimp [T,A]
      rw [prod_one_add,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      have hps : p∉s := fun h => hp (mem_powerset.1 hs h)
      rw [prod_insert hps,sum_insert hps]
      ring
    rw [sum_powerset_insert hp,prod_insert hp,sum_insert hp,hrest]
    change A+(w p*L p*T+w p*A) ≤ ((1+w p)*T)*(w p*L p+E)
    have le := mul_le_mul_of_nonneg_left ih (by linarith [hw p] : 0≤1+w p)
    change (1+w p)*A ≤ (1+w p)*(T*E) at le
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (w p)) (hL p)) ht]

/-- Subsets with prime product at most Y^16 retain at least half the finite Euler product. -/
lemma half_product (Y : ℕ) (hY : 2≤Y) (P : Finset ℕ) (hP : P⊆Y.primesLE)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (hle : ∀ p∈P, w p ≤ 4/(p:ℝ)) :
    (∏p∈P,(1+w p))/2 ≤ ∑ s∈truncatedSubsets P (Y^16),∏p∈s,w p := by
  let T := ∏p∈P,(1+w p)
  let S := truncatedSubsets P (Y^16)
  let H := P.powerset.filter fun s => ¬ (∏p∈s,p) ≤ Y^16
  have hl (p : ℕ) : 0≤log (p:ℝ) := log_natCast_nonneg p
  have hT : 0≤T := prod_nonneg fun p _ => by linarith [hw p]
  have hmass : (∑p∈P,w p*log p) ≤ 8*log Y := by
    calc
      _ ≤ ∑ p∈P,(4/(p:ℝ))*log p := sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hle p hp) (hl p)
      _ = 4*(∑p∈P,log p/(p:ℝ)) := by rw [mul_sum];apply sum_congr rfl;intro p hp;ring
      _ ≤ 4*(∑p∈Y.primesLE,log p/(p:ℝ)) := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => div_nonneg (hl p) (by positivity))) (by norm_num)
      _ ≤ _ := by linarith [prime_log_moment Y (by omega)]
  have hm := (log_moment P w (fun p => log p) hw hl).trans (mul_le_mul_of_nonneg_left hmass hT)
  have hh1 : (16*log Y)*(∑ s∈H,∏p∈s,w p) ≤
      (∑ s∈P.powerset,(∏p∈s,w p)*(∑p∈s,log p)) := by
    rw [mul_sum]
    apply (sum_le_sum (g:=fun s : Finset ℕ => (∏p∈s,w p)*(∑p∈s,log p)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun s _ _ =>
        mul_nonneg (prod_nonneg fun p _ => hw p) (sum_nonneg fun p _ => hl p)))
    intro s hs
    obtain ⟨hsP,hd⟩ := mem_filter.1 hs
    have hq (p) (hp : p∈s) := (Nat.mem_primesLE.1 (hP (mem_powerset.1 hsP hp))).2
    have hL : 16*log (Y:ℝ) ≤ ∑p∈s,log p := by
      rw [←log_prod (fun p hp => by exact_mod_cast (hq p hp).ne_zero),←Nat.cast_prod,
        ←show log ((Y:ℝ)^16)=16*log Y by rw [Real.log_pow];norm_num]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (Nat.le_of_not_ge hd)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hL (prod_nonneg fun p _ => hw p)
  have hlog : 0<log (Y:ℝ) := log_pos (by exact_mod_cast (show 1<Y by omega))
  have hhalf : 2*(∑ s∈H,∏p∈s,w p)≤T := by
    apply le_of_mul_le_mul_right (a:=8*log Y) _ (by positivity)
    linarith [hh1.trans hm]
  have hsum : (∑ s∈S,∏p∈s,w p)+(∑ s∈H,∏p∈s,w p)=T :=
    (sum_filter_add_sum_filter_not _ _ _).trans (prod_one_add _).symm
  change T/2 ≤ ∑ s∈S,∏p∈s,w p
  linarith

/-- Uniform series bound at sixteenth-power cutoffs, allowing any fixed
finite set of excluded primes and any larger nonnegative local weights. -/
theorem subset_series_lower (bad : Finset ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ g : ℕ → ℝ,
      (∀ p∈Y.primesLE \ bad,4/(p:ℝ)≤g p) →
      c*(log ((Y:ℝ)+1))^4 ≤ ∑ s∈truncatedSubsets (Y.primesLE \ bad) (Y^16),∏p∈s,g p := by
  obtain ⟨c,hc,hprod⟩ := euler_product_lower
  let loss := ∏p∈bad,(1+4/(p:ℝ))
  have hpos : 0<loss := prod_pos fun p _ => by positivity
  refine ⟨c/(2*loss),by positivity,?_⟩
  intro Y hY g hg
  let P := Y.primesLE \ bad
  let E := Y.primesLE ∩ bad
  have he : ∏p∈E,(1+4/(p:ℝ)) ≤ loss :=
    prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hP : P⊆Y.primesLE := sdiff_subset
  have hsplit : (∏p∈P,(1+4/(p:ℝ)))*(∏p∈E,(1+4/(p:ℝ)))=∏p∈Y.primesLE,(1+4/(p:ℝ)) := by
    have hset : Y.primesLE \ E=P := by ext x;simp [E,P]
    rw [←hset,prod_sdiff (show E⊆Y.primesLE from inter_subset_left)]
  have hp0 : 0≤∏p∈P,(1+4/(p:ℝ)) := prod_nonneg fun p _ => by positivity
  have hh := (hprod Y).trans (hsplit.ge.trans (mul_le_mul_of_nonneg_left he hp0))
  calc
    _ ≤ (∏p∈P,(1+4/(p:ℝ)))/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
    _ ≤ _ := (half_product Y hY P hP _ (fun _ => by positivity) (fun _ _ => le_rfl)).trans (sum_le_sum fun s hs =>
      prod_le_prod (fun p _ => by positivity) fun p hp =>
        hg p (mem_powerset.1 (mem_filter.1 hs).1 hp))


/-- Integer arguments represented by squarefree subsets after removing the excluded primes. -/
def squarefreeRange (bad : Finset ℕ) (R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter fun d => Squarefree d ∧ Disjoint d.primeFactors bad

/-- Unique prime factorization identifies the truncated subset and divisor sums exactly. -/
theorem sum_squarefreeRange (bad : Finset ℕ) (R : ℕ) (g : ℕ → ℝ) :
    (∑ s∈truncatedSubsets (R.primesLE \ bad) R,∏p∈s,g p) =
      ∑ d∈squarefreeRange bad R,∏p∈d.primeFactors,g p := by
  classical
  let S := truncatedSubsets (R.primesLE \ bad) R
  have hsP {s : Finset ℕ} (hs : s∈S) : s⊆R.primesLE \ bad := mem_powerset.1 (mem_filter.1 hs).1
  have primeS {s : Finset ℕ} (hs : s∈S) (p) (hp : p∈s) : p.Prime :=
    (Nat.mem_primesLE.1 (mem_sdiff.1 (hsP hs hp)).1).2
  refine Finset.sum_bij' (fun s _ => ∏p∈s,p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hsf : Squarefree (∏p∈s,p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
        fun p hp => (primeS hs p hp).squarefree
      exact (Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (primeS hs p hp) (primeS hs q hq)).2 hpq))
    refine mem_filter.2 ⟨mem_Icc.2 ⟨prod_pos (fun p hp => (primeS hs p hp).pos),(mem_filter.1 hs).2⟩, hsf,?_⟩
    rw [Nat.primeFactors_prod (primeS hs),Finset.disjoint_left]
    exact fun p hp => (mem_sdiff.1 (hsP hs hp)).2
  · intro d hd
    obtain ⟨hdr,hds,hdc⟩ := mem_filter.1 hd
    refine mem_filter.2 ⟨mem_powerset.2 (fun p hp => ?_),?_⟩
    · exact mem_sdiff.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd (mem_Icc.1 hdr).1
        (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.1 hdr).2,Nat.prime_of_mem_primeFactors hp⟩,
        Finset.disjoint_left.1 hdc hp⟩
    · simpa [Nat.prod_primeFactors_of_squarefree hds] using (mem_Icc.1 hdr).2
  · exact fun s hs => Nat.primeFactors_prod (primeS hs)
  · exact fun d hd => Nat.prod_primeFactors_of_squarefree (mem_filter.1 hd).2.1
  · intro s hs
    rw [Nat.primeFactors_prod (primeS hs)]

private theorem all_cutoffs (bad : Finset ℕ) (F : (ℕ → ℝ) → ℕ → Prop)
    (hmono : ∀ {g Y R}, Y ≤ R → F g R → F g Y)
    (hnon : ∀ {g R}, F g R → ∀ p∈R.primesLE \ bad, 0 ≤ g p)
    (hsmall : ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ g : ℕ → ℝ, F g Y →
      c*(log ((Y:ℝ)+1))^4 ≤ ∑ s∈truncatedSubsets (Y.primesLE \ bad) (Y^16),∏p∈s,g p) :
    ∃ c : ℝ, 0<c ∧ ∀ R : ℕ, 2^16≤R → ∀ g : ℕ → ℝ, F g R →
      c*(log R)^4 ≤ ∑ d∈squarefreeRange bad R,∏p∈d.primeFactors,g p := by
  obtain ⟨c,hc,hcY⟩ := hsmall
  refine ⟨c/16^4,by positivity,?_⟩
  intro R hR g hg
  let Y := Nat.nthRoot 16 R
  have hY : 2 ≤ Y := (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).2 hR
  have hYR : Y^16 ≤ R := Nat.pow_nthRoot_le (.inl (by decide))
  have hYle : Y ≤ R := (Nat.le_self_pow (by decide : 16 ≠ 0) Y).trans hYR
  have hhi := Nat.lt_pow_nthRoot_add_one (by decide : 16 ≠ 0) R
  have hlog : log (R:ℝ) ≤ 16*log ((Y:ℝ)+1) := by
    have hreal : (R:ℝ) ≤ ((Y:ℝ)+1)^16 := by exact_mod_cast hhi.le
    simpa using log_le_log (by exact_mod_cast (show 0<R by omega)) hreal
  have hpow := pow_le_pow_left₀ (log_natCast_nonneg R) hlog 4
  rw [mul_pow] at hpow
  rw [←sum_squarefreeRange]
  calc
    _ ≤ c*(log ((Y:ℝ)+1))^4 := by nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
    _ ≤ _ := (hcY Y hY g (hmono hYle hg)).trans (sum_le_sum_of_subset_of_nonneg (fun s hs => by
      obtain ⟨hsP,hsR⟩ := mem_filter.1 hs
      refine mem_filter.2 ⟨mem_powerset.2 (fun p hp => ?_),hsR.trans hYR⟩
      obtain ⟨hpY,hpb⟩ := mem_sdiff.1 (mem_powerset.1 hsP hp)
      exact mem_sdiff.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.mem_primesLE.1 hpY).1.trans hYle,(Nat.mem_primesLE.1 hpY).2⟩,hpb⟩)
      (fun s hs _ => prod_nonneg fun p hp => hnon hg p (mem_powerset.1 (mem_filter.1 hs).1 hp)))

/-- A logarithmic fourth-power lower bound, uniformly for all sufficiently large
integer truncation levels and every eligible dimension-four weight. -/
theorem squarefree_series_lower (bad : Finset ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ R : ℕ, 2^16≤R → ∀ g : ℕ → ℝ,
      (∀ p∈R.primesLE \ bad, 4/(p:ℝ) ≤ g p) →
      c*(log R)^4 ≤ ∑ d∈squarefreeRange bad R,∏p∈d.primeFactors,g p := by
  apply all_cutoffs bad (fun g R => ∀ p∈R.primesLE \ bad, 4/(p:ℝ) ≤ g p) _ _ (subset_series_lower bad)
  · intro g Y R hYR h p hp
    obtain ⟨hpY,hpb⟩ := mem_sdiff.1 hp
    exact h p (mem_sdiff.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.mem_primesLE.1 hpY).1.trans hYR,(Nat.mem_primesLE.1 hpY).2⟩,hpb⟩)
  · exact fun h p hp => (by positivity : 0≤4/(p:ℝ)).trans (h p hp)


/-- Dimension four survives any fixed O(p⁻²) loss in the local weights. -/
theorem subset_series_lower_with_error (bad : Finset ℕ) (C : ℝ) (hC : 0≤C) :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ g : ℕ → ℝ,
      (∀ p∈Y.primesLE \ bad, 0 ≤ g p ∧ 4/(p:ℝ)-C/(p:ℝ)^2 ≤ g p) →
      c*(log ((Y:ℝ)+1))^4 ≤ ∑ s∈truncatedSubsets (Y.primesLE \ bad) (Y^16),∏p∈s,g p := by
  obtain ⟨c,hc,hh⟩ := subset_series_lower bad
  obtain ⟨B,hB,hpert⟩ := euler_product_perturbation C hC
  refine ⟨c/(2*B),by positivity,?_⟩
  intro Y hY g hg
  let P := Y.primesLE \ bad
  let w (p : ℕ) : ℝ := max 0 (min (4/(p:ℝ)) (g p))
  have hw (p) : 0 ≤ w p := le_max_left ..
  have hmin (p) : w p ≤ 4/(p:ℝ) := max_le (by positivity) (min_le_left ..)
  have hdom (p) (hp : p∈P) : w p ≤ g p := max_le (hg p hp).1 (min_le_right ..)
  have hlow (p) (hp : p∈P) : 4/(p:ℝ)-C/(p:ℝ)^2 ≤ w p :=
    (le_min (sub_le_self _ (by positivity)) (hg p hp).2).trans (le_max_right ..)
  have hbase := hh Y hY (fun p => 4/(p:ℝ)) (fun _ _ => le_rfl)
  have hfull : c*(log ((Y:ℝ)+1))^4 ≤ ∏p∈P,(1+4/(p:ℝ)) := by
    rw [prod_one_add]
    exact hbase.trans (sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun s _ _ => prod_nonneg fun p _ => by positivity))
  have hhalf := half_product Y hY P sdiff_subset w hw (fun p _ => hmin p)
  calc
    _ ≤ (∏p∈P,(1+w p))/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hfull.trans (hpert P w (fun p _ => hw p) hlow)]
    _ ≤ _ := hhalf.trans (sum_le_sum fun s hs => prod_le_prod (fun p _ => hw p)
      (fun p hp => hdom p (mem_powerset.1 (mem_filter.1 hs).1 hp)))

/-- For every finite excluded set and every fixed C ≥ 0, the truncated
multiplicative squarefree sum is ≫ log⁴ R, uniformly in all admissible weights. -/
theorem squarefree_series_lower_with_error (bad : Finset ℕ) (C : ℝ) (hC : 0≤C) :
    ∃ c : ℝ, 0<c ∧ ∀ R : ℕ, 2^16≤R → ∀ g : ℕ → ℝ,
      (∀ p∈R.primesLE \ bad, 0 ≤ g p ∧ 4/(p:ℝ)-C/(p:ℝ)^2 ≤ g p) →
      c*(log R)^4 ≤ ∑ d∈squarefreeRange bad R,∏p∈d.primeFactors,g p := by
  apply all_cutoffs bad (fun g R => ∀ p∈R.primesLE \ bad, 0 ≤ g p ∧ 4/(p:ℝ)-C/(p:ℝ)^2 ≤ g p)
    _ _ (subset_series_lower_with_error bad C hC)
  · intro g Y R hYR h p hp
    obtain ⟨hpY,hpb⟩ := mem_sdiff.1 hp
    exact h p (mem_sdiff.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.mem_primesLE.1 hpY).1.trans hYR,(Nat.mem_primesLE.1 hpY).2⟩,hpb⟩)
  · exact fun h p hp => (h p hp).1

end A399669.EnergySelberg
#print axioms A399669.EnergySelberg.subset_series_lower
#print axioms A399669.EnergySelberg.squarefree_series_lower
#print axioms A399669.EnergySelberg.squarefree_series_lower_with_error
