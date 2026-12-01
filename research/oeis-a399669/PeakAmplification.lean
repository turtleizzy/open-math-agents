import PeakCounts

namespace A399669
open Filter Topology

/-- A refinement at a fresh prime with the largest local pair coefficient. -/
def PeakRefinement : Prop := ∀ m a p : ℕ, 0 < m → p.Prime → ¬p ∣ 2*m →
  ∃ b : ℕ, b ≡ a [MOD m] ∧ (m:ℝ)*meanCoefficient m a*(1+1/(p:ℝ)) ≤
    ((m*p:ℕ):ℝ)*meanCoefficient (m*p) b

private theorem primes_with_large_reciprocal_sum (M : ℕ) (K : ℝ) :
    ∃ P : Finset ℕ, (∀ p∈P,p.Prime ∧ M<p) ∧ K < ∑ p∈P,1/(p:ℝ) := by
  classical
  let f (n : ℕ) := if n.Prime then 1/(n:ℝ) else 0
  have hnon : ¬Summable f := by
    have he : f = Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) := by
      funext n
      by_cases hp : n.Prime <;> simp [f,hp]
    rw [he]
    exact not_summable_one_div_on_primes
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by
    dsimp [f];split <;> positivity)).1 hnon
  obtain ⟨N,hN,hK⟩ := ((eventually_ge_atTop (M+1)).and
    (ht.eventually_gt_atTop (K+∑ n∈Finset.range (M+1),f n))).exists
  let P := (Finset.Ico (M+1) N).filter Nat.Prime
  refine ⟨P,fun p hp => ⟨(Finset.mem_filter.1 hp).2,(Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).1⟩,?_⟩
  have he : (∑ p∈P,1/(p:ℝ))=∑ p∈Finset.Ico (M+1) N,f p := by rw [Finset.sum_filter]
  rw [he]
  linarith [Finset.sum_range_add_sum_Ico f hN]

private theorem refine_set (step : PeakRefinement) (m a : ℕ) (hm : 0 < m) (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime ∧ 2*m<p) :
    ∃ b : ℕ, b ≡ a [MOD m] ∧ (m:ℝ)*meanCoefficient m a*(1+∑ p∈P,1/(p:ℝ)) ≤
      ((m*∏ p∈P,p:ℕ):ℝ)*meanCoefficient (m*∏ p∈P,p) b := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨a,Nat.ModEq.rfl,by simp⟩
  | @insert p P hp ih =>
    obtain ⟨pp,hlarge⟩ := hP p (by simp)
    have hold (q : ℕ) (hq : q∈P) := hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨c,hc,hbefore⟩ := ih hold
    let M := m*∏ q∈P,q
    have hM : 0 < M := Nat.mul_pos hm (Finset.prod_pos fun q hq => (hold q hq).1.pos)
    have hpm : p.Coprime (2*m) := pp.coprime_iff_not_dvd.2 fun hd => by
      have := Nat.le_of_dvd (by omega : 0<2*m) hd
      omega
    have hprime : p.Coprime (2*M) := by
      dsimp [M]
      rw [←Nat.mul_assoc]
      exact hpm.mul_right (Nat.coprime_prod_right_iff.2 fun q hq =>
        (Nat.coprime_primes pp (hold q hq).1).2 fun he => hp (he ▸ hq))
    obtain ⟨b,he,hafter⟩ := step M c p hM pp (pp.coprime_iff_not_dvd.1 hprime)
    refine ⟨b,(he.of_dvd (dvd_mul_right ..)).trans hc,?_⟩
    rw [Finset.sum_insert hp,Finset.prod_insert hp,show m*(p*∏ q∈P,q)=M*p by dsimp [M];ring]
    let E := (m:ℝ)*meanCoefficient m a
    let S := ∑ q∈P,1/(q:ℝ)
    have hE : 0 ≤ E := mul_nonneg (by positivity) (meanCoefficient_pos m a hm).le
    have hS : 0 ≤ S := by dsimp [S];positivity
    have hp0 : 0 ≤ (1/(p:ℝ)) := by positivity
    change E*(1+(1/(p:ℝ)+S)) ≤ _
    apply le_trans _ hafter
    calc
      _ ≤ (E*(1+S))*(1+1/(p:ℝ)) := by nlinarith only [mul_nonneg (mul_nonneg hE hS) hp0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hbefore (by positivity)

theorem refined_mean_unbounded (step : PeakRefinement) (m a : ℕ) (hm : 0 < m) (A : ℝ) :
    ∃ M b : ℕ, 0 < M ∧ m ∣ M ∧ b ≡ a [MOD m] ∧ A < M*meanCoefficient M b := by
  let E := (m:ℝ)*meanCoefficient m a
  have hE : 0 < E := mul_pos (by exact_mod_cast hm) (meanCoefficient_pos m a hm)
  obtain ⟨P,hP,hK⟩ := primes_with_large_reciprocal_sum (2*m) (A/E)
  obtain ⟨b,he,hh⟩ := refine_set step m a hm P hP
  refine ⟨m*∏ p∈P,p,b,Nat.mul_pos hm (Finset.prod_pos fun p hp => (hP p hp).1.pos),
    dvd_mul_right ..,he,lt_of_lt_of_le ?_ hh⟩
  have h := (div_lt_iff₀ hE).1 hK
  change A < E*(1+_)
  linarith

theorem many_peaks_of_refinement (step : PeakRefinement) (L m a : ℕ) (hm : 0 < m)
    (A : ℝ) (hA : 0≤A) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (richAbove L m a X (A*X/(Real.log X)^2)).card := by
  obtain ⟨M,b,hM,hd,he,hlarge⟩ := refined_mean_unbounded step m a hm (8*A)
  obtain ⟨d,hpos,hpeak⟩ := peaks_of_mean L M b hM hA hlarge
  refine ⟨d,hpos,?_⟩
  filter_upwards [hpeak] with X hX
  apply le_trans hX
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hx,hnL,hnm,hh⟩ := Finset.mem_filter.1 hn
  exact Finset.mem_filter.2 ⟨hx,hnL,(hnm.of_dvd hd).trans he,hh⟩

end A399669
#print axioms A399669.many_peaks_of_refinement
