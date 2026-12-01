import GrowingHistory

namespace A399669
open Filter Real Topology

/-- Eligible partners that have no prime at the preceding H even shifts. -/
def quietPartners (H N : ℕ) := (Nat.primesLE N).filter fun q =>
  2<q ∧ ∀ j∈Finset.Icc 1 H, ¬(q-2*j).Prime

private theorem quiet_spacing {p q H N : ℕ} (hp : p∈quietPartners H N) (hq : q∈quietPartners H N)
    (hpq : p<q) : p+2*H<q := by
  obtain ⟨hp',hp2,_⟩ := Finset.mem_filter.1 hp
  obtain ⟨hq',hq2,hprev⟩ := Finset.mem_filter.1 hq
  have pp := (Nat.mem_primesLE.1 hp').2
  have pq := (Nat.mem_primesLE.1 hq').2
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := pq.odd_of_ne_two (by omega)
  by_contra! h
  have h1 : 1≤v-u := by omega
  have hH : v-u≤H := by omega
  have he : q-2*(v-u)=p := by omega
  exact hprev _ (Finset.mem_Icc.2 ⟨h1,hH⟩) (he ▸ pp)

/-- Long prime-free intervals ending at odd primes are disjoint. -/
theorem quiet_card (H N : ℕ) : (quietPartners H N).card ≤ N/(2*H+1)+1 := by
  let D := 2*H+1
  have hD : 0<D := by dsimp [D];omega
  apply (Finset.card_le_card_of_injOn (t:=Finset.range (N/D+1)) (fun q => q/D) ?_ ?_).trans_eq (Finset.card_range _)
  · intro q hq
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.mem_primesLE.1 (Finset.mem_filter.1 hq).1).1))
  · intro p hp q hq he
    dsimp at he
    have hp' := Nat.div_add_mod p D
    have hq' := Nat.div_add_mod q D
    have hm1 := Nat.mod_lt p hD
    have hm2 := Nat.mod_lt q hD
    rw [he] at hp'
    have hh (p q : ℕ) (h1 : p∈quietPartners H N) (h2 : q∈quietPartners H N) (h3 : p<q) :
        p+D≤q := quiet_spacing h1 h2 h3
    rcases lt_trichotomy p q with h|h|h
    · have := hh p q hp hq h
      omega
    · exact h
    · have := hh q p hq hp h
      omega

theorem previousMass_le_quiet (H m a B X : ℕ) :
    previousMass H m a B X ≤ (2*X+2).primeCounting*((2*X+2)/(2*H+1)+1) := by
  let N := 2*X+2
  have hs : countedPairs H m a B X ⊆ (Nat.primesLE N ×ˢ quietPartners H N) := by
    rintro ⟨p,q⟩ hz
    obtain ⟨ha,hq,_,hg⟩ := Finset.mem_filter.1 hz
    obtain ⟨hp',hq'⟩ := Finset.mem_product.1 (Finset.mem_filter.1 ha).1
    exact Finset.mem_product.2 ⟨hp',Finset.mem_filter.2 ⟨hq',hq,hg⟩⟩
  rw [previousMass_eq_pairs]
  apply (Finset.card_le_card hs).trans
  rw [Finset.card_product,Nat.primesLE_card_eq_primeCounting]
  exact Nat.mul_le_mul_left _ (quiet_card H N)

/-- When the history grows faster than log X, the normalized total tends to
zero, uniformly over any fixed index progression and finite starting cutoff. -/
theorem superlogarithmic_mean_zero (m a B : ℕ) (H : ℕ → ℕ)
    (hH : Tendsto (fun X : ℕ => log X/((H X:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (previousMass (H X) m a B X:ℝ)*(log X/X)^2) atTop (𝓝 0) := by
  let N (X : ℕ) := 2*X+2
  have ht : Tendsto N atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop k).mono fun X hx => by dsimp [N];omega
  have hlim : Tendsto (fun X : ℕ => 32*(log X/((H X:ℝ)+1))+8*(log X/X)) atTop (𝓝 0) := by
    simpa using (hH.const_mul 32).add (log_weight_zero.const_mul 8)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall fun X => by positivity
  · filter_upwards [ht.eventually primes_eventual_cap,eventually_ge_atTop (2:ℕ)] with X hp hx
    have hx1 : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
    have hx0 : 0<(X:ℝ) := by linarith
    have hl := log_pos hx1
    have hN : (N X:ℝ) ≤ 4*X := by exact_mod_cast (show N X≤4*X by dsimp [N];omega)
    have hln : log (X:ℝ) ≤ log (N X:ℝ) := log_le_log hx0
      (by exact_mod_cast (show X≤N X by dsimp [N];omega))
    have hp' : ((N X).primeCounting:ℝ) ≤ 2*(4*X)/log X := hp.trans (by gcongr)
    let D := 2*H X+1
    have hd : ((N X/D:ℕ):ℝ)*D ≤ N X := by exact_mod_cast Nat.div_mul_le_self (N X) D
    have hD : (H X:ℝ)+1≤D := by dsimp [D];push_cast;linarith
    have hq : ((N X/D:ℕ):ℝ) ≤ 4*X/((H X:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans (hd.trans hN)
    have hm : (previousMass (H X) m a B X:ℝ) ≤ ((N X).primeCounting:ℝ)*(((N X/D:ℕ):ℝ)+1) := by
      exact_mod_cast previousMass_le_quiet (H X) m a B X
    calc
      _ ≤ (2*(4*X)/log X)*(4*X/((H X:ℝ)+1)+1)*(log X/X)^2 := by
        apply mul_le_mul_of_nonneg_right (hm.trans ?_) (sq_nonneg _)
        exact mul_le_mul hp' (by linarith) (by positivity) (by positivity)
      _ = _ := by field_simp;ring

end A399669
#print axioms A399669.quiet_card
#print axioms A399669.superlogarithmic_mean_zero
