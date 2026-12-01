import PartitionPairs

namespace A399669
open Filter Topology

/-- Pairs in reduced residue classes, before imposing the novelty conditions. -/
def reducedPairs (m a X : ℕ) := (progressionPairs m a X).filter fun z =>
  z.1.Coprime (2*m) ∧ z.2.Coprime (2*m)

private lemma reduce_loss (m a X : ℕ) (hm : 0 < m) :
    (progressionPairs m a X).card ≤ (reducedPairs m a X).card +
      2*(2*m+1)*(2*X+2).primeCounting := by
  let N := 2*X+2
  let M := 2*m
  let S := (Finset.range (M+1)).product (Nat.primesLE N)
  let T := (Nat.primesLE N).product (Finset.range (M+1))
  have hM : 0<M := by dsimp [M];omega
  have hsmall {p : ℕ} (hp : p.Prime) (hn : ¬p.Coprime M) : p∈Finset.range (M+1) := by
    have hd : p ∣ M := by simpa only [hp.coprime_iff_not_dvd,not_not] using hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hM hd))
  have hs : progressionPairs m a X ⊆ (reducedPairs m a X ∪ S) ∪ T := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := Finset.mem_product.1 (Finset.mem_filter.1 h).1
    by_cases h1 : p.Coprime M
    · by_cases h2 : q.Coprime M
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h,h1,h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨hp,hsmall (Nat.mem_primesLE.1 hq).2 h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.2 ⟨hsmall (Nat.mem_primesLE.1 hp).2 h1,hq⟩))
  have hcS : S.card=(M+1)*N.primeCounting := by simp [S,Nat.primesLE_card_eq_primeCounting]
  have hcT : T.card=(M+1)*N.primeCounting := by simp [T,Nat.primesLE_card_eq_primeCounting,mul_comm]
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_union_le (reducedPairs m a X ∪ S) T
  have h3 := Finset.card_union_le (reducedPairs m a X) S
  change _ ≤ _+2*(M+1)*N.primeCounting
  rw [mul_assoc]
  omega

def omittedPairBudget (L m B N : ℕ) :=
  (2*B+3)^2 + (2+2*(2*m+1)+(badPartners L N).card)*N.primeCounting

theorem mass_difference_bound (L m a B X : ℕ) (hm : 0 < m) :
    |(previousMass L m a B X:ℝ)-(reducedPairs m a X).card| ≤ omittedPairBudget L m B (2*X+2) := by
  have hl := pair_loss_bound L m a B X
  have hr := reduce_loss m a X hm
  have hi : (reducedPairs m a X).card ≤ (progressionPairs m a X).card :=
    Finset.card_le_card (Finset.filter_subset ..)
  have hj : previousMass L m a B X ≤ (progressionPairs m a X).card := by
    rw [previousMass_eq_pairs]
    exact Finset.card_le_card (Finset.filter_subset ..)
  have h1 : (2+(badPartners L (2*X+2)).card)*(2*X+2).primeCounting ≤
      (2+2*(2*m+1)+(badPartners L (2*X+2)).card)*(2*X+2).primeCounting := by gcongr;omega
  have h2 : 2*(2*m+1)*(2*X+2).primeCounting ≤
      (2+2*(2*m+1)+(badPartners L (2*X+2)).card)*(2*X+2).primeCounting := by gcongr;omega
  unfold omittedPairBudget
  apply abs_le.2
  constructor
  · apply (neg_le_sub_iff_le_add).2
    exact_mod_cast (show (reducedPairs m a X).card ≤ _+_ by omega)
  · apply (sub_le_iff_le_add).2
    exact_mod_cast (show previousMass L m a B X ≤ _+_ by omega)

private lemma all_prime_count_asymptotic :
    Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*(Real.log N/N)) atTop (𝓝 1) := by
  have ht := primeClassAsymptotic 1 0 (by decide) (by decide)
  simpa only [Nat.modEq_one,Finset.filter_true,Nat.primesLE_card_eq_primeCounting,Nat.totient_one,
    Nat.cast_one,inv_one,mul_div_assoc] using ht

lemma log_weight_zero :
    Tendsto (fun X : ℕ => Real.log X/(X:ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- Omitting fixed small primes and partners with one of finitely many
previous prime neighbours has zero effect on the normalized total. -/
theorem omitted_pair_budget_negligible (L m B : ℕ) :
    Tendsto (fun X : ℕ => (omittedPairBudget L m B (2*X+2):ℝ)*(Real.log X/X)^2) atTop (𝓝 0) := by
  let w (x : ℕ) := Real.log x/(x:ℝ)
  let N (x : ℕ) := 2*x+2
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun X => by dsimp [N];omega) tendsto_id
  have hp := all_prime_count_asymptotic.comp hN
  have hb := (badPartners_negligible L).comp hN
  have h0 := log_weight_zero.comp hN
  let k : ℝ := 2+2*((2*m+1:ℕ):ℝ)
  let b : ℝ := ((2*B+3:ℕ):ℝ)^2
  have hlim : Tendsto (fun X : ℕ => 16*(b*(w (N X))^2+
      (k*w (N X)+(badPartners L (N X)).card*w (N X))*((N X).primeCounting*w (N X))))
      atTop (𝓝 0) := by
    simpa [w,Function.comp_def] using (((h0.pow 2).const_mul b).add (((h0.const_mul k).add hb).mul hp)).const_mul 16
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with X
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hx : (0:ℝ)<X := by exact_mod_cast hX
    have hn : (0:ℝ)<N X := by dsimp [N];positivity
    have hlog : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hh : Real.log (X:ℝ) ≤ Real.log (N X:ℝ) := Real.log_le_log hx
      (by exact_mod_cast (show X≤N X by dsimp [N];omega))
    have h4 : (N X:ℝ) ≤ 4*X := by exact_mod_cast (show N X≤4*X by dsimp [N];omega)
    have hw : w X ≤ 4*w (N X) := by
      dsimp [w]
      rw [←mul_div_assoc,div_le_div_iff₀ hx hn]
      nlinarith [mul_le_mul_of_nonneg_left h4 hlog,mul_le_mul_of_nonneg_right hh hx.le]
    have hw0 : 0 ≤ w X := div_nonneg hlog hx.le
    have hsq := pow_le_pow_left₀ hw0 hw 2
    change (omittedPairBudget L m B (N X):ℝ)*(w X)^2 ≤ _
    apply (mul_le_mul_of_nonneg_left hsq (by positivity : 0≤(omittedPairBudget L m B (N X):ℝ))).trans
    unfold omittedPairBudget
    push_cast
    dsimp [b,k]
    push_cast
    exact le_of_eq (by ring)

end A399669
#print axioms A399669.mass_difference_bound
#print axioms A399669.omitted_pair_budget_negligible
