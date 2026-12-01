import Mathlib

namespace A399669
open Filter Topology

/-- The normalized prime count for a single fixed reduced residue class. -/
def PrimeClassAsymptotic : Prop := ∀ d h : ℕ, 0 < d → h.Coprime d →
  Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun q => q ≡ h [MOD d])).card:ℝ)
    *Real.log X/X) atTop (𝓝 ((d.totient:ℝ)⁻¹))

/-- Primes in one fixed residue class after removing one residue at each sieve prime. -/
def shiftedWheel (h d : ℕ) (P : Finset ℕ) (X : ℕ) := (Nat.primesLE X).filter fun q =>
  q ≡ h [MOD d] ∧ ∀ p∈P, ¬q ≡ h [MOD p]

private lemma shiftedWheel_split {p d : ℕ} (hdp : d.Coprime p) (h X : ℕ) (P : Finset ℕ) :
    (shiftedWheel h d (insert p P) X).card + (shiftedWheel h (d*p) P X).card =
      (shiftedWheel h d P X).card := by
  let A := shiftedWheel h d P X
  let B := shiftedWheel h (d*p) P X
  have hs : B ⊆ A := by
    intro q hq
    obtain ⟨hprime,hd,hP⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨hprime,hd.of_dvd (dvd_mul_right ..),hP⟩
  have he : shiftedWheel h d (insert p P) X = A \ B := by
    ext q
    simp only [A,B,shiftedWheel,Finset.mem_sdiff,Finset.mem_filter,Finset.forall_mem_insert,
      ←Nat.modEq_and_modEq_iff_modEq_mul hdp]
    tauto
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card hs

/-- The limiting proportion is a product of exact factors for the distinct sieve primes. -/
theorem shiftedWheel_density (hAP : PrimeClassAsymptotic) (h : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P,p.Prime ∧ h.Coprime p) (d : ℕ) (hd : 0 < d) (hc : h.Coprime d)
    (hcop : ∀ p∈P,d.Coprime p) :
    Tendsto (fun X : ℕ => ((shiftedWheel h d P X).card:ℝ)*Real.log X/X)
      atTop (𝓝 ((d.totient:ℝ)⁻¹ * ∏ p∈P,(1-(p.totient:ℝ)⁻¹))) := by
  classical
  induction P using Finset.induction_on generalizing d with
  | empty => simpa [shiftedWheel] using hAP d h hd hc
  | @insert p P hp ih =>
    obtain ⟨pp,hph⟩ := hP p (by simp)
    have hP' (q) (hq : q∈P) := hP q (Finset.mem_insert_of_mem hq)
    have hcop' (q) (hq : q∈P) := hcop q (Finset.mem_insert_of_mem hq)
    have hdp := hcop p (by simp)
    have h1 := ih hP' d hd hc hcop'
    have h2 := ih hP' (d*p) (Nat.mul_pos hd pp.pos) (Nat.coprime_mul_iff_right.2 ⟨hc,hph⟩)
      (fun q hq => (hcop' q hq).mul_left ((Nat.coprime_primes pp (hP' q hq).1).2
        (fun he => hp (he ▸ hq))))
    have hcensus (X : ℕ) : ((shiftedWheel h d (insert p P) X).card:ℝ) * Real.log X/X =
        (shiftedWheel h d P X).card * Real.log X/X -
          (shiftedWheel h (d*p) P X).card * Real.log X/X := by
      have he : ((shiftedWheel h d (insert p P) X).card:ℝ) +
          (shiftedWheel h (d*p) P X).card = (shiftedWheel h d P X).card := by
        exact_mod_cast shiftedWheel_split hdp h X P
      rw [←he]
      ring
    simp_rw [hcensus]
    have hlim := h1.sub h2
    rw [Nat.totient_mul hdp,Nat.cast_mul,mul_inv_rev] at hlim
    rw [Finset.prod_insert hp]
    convert hlim using 1
    ring

/-- A fixed shift of the primes intersects the primes with relative density zero. -/
def shiftedPrimePairs (h X : ℕ) : Finset ℕ := (Nat.primesLE X).filter fun q => (q-h).Prime

private theorem small_sieve_product (h : ℕ) (hh : 0<h) {ε : ℝ} (hε : 0<ε) :
    ∃ P : Finset ℕ, (∀ p∈P,p.Prime ∧ h.Coprime p) ∧
      (∏ p∈P,(1-(p.totient:ℝ)⁻¹)) < ε := by
  classical
  let f (n : ℕ) := if n.Prime then 1/(n:ℝ) else 0
  have hn : ¬Summable f := by
    have he : f = Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) := by
      funext n
      by_cases hp : n.Prime <;> simp [f,hp]
    rw [he]
    exact not_summable_one_div_on_primes
  have hn' := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by
    dsimp [f];split <;> positivity)).1 hn
  obtain ⟨N,hN,hbig⟩ := ((eventually_ge_atTop (h+1)).and
    (hn'.eventually_gt_atTop (-Real.log ε+∑ p∈Finset.range (h+1),f p))).exists
  let P := (Finset.Ico (h+1) N).filter Nat.Prime
  have prime (p : ℕ) (hp : p∈P) := (Finset.mem_filter.1 hp).2
  refine ⟨P,fun p hp => ⟨prime p hp,((prime p hp).coprime_iff_not_dvd.2 (fun hd => by
    have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).1
    have := Nat.le_of_dvd hh hd
    omega)).symm⟩,?_⟩
  have hpart := Finset.sum_range_add_sum_Ico f hN
  have hmass : -Real.log ε < ∑ p∈P,1/(p:ℝ) := by
    have he : (∑ p∈P,1/(p:ℝ))=∑ p∈Finset.Ico (h+1) N,f p := by rw [Finset.sum_filter]
    rw [he]
    linarith
  calc
    _ ≤ ∏ p∈P,Real.exp (-(1/(p:ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hu : 1 ≤ p.totient := Nat.totient_pos.2 (prime p hp).pos
        have hv : (1:ℝ) ≤ p.totient := by exact_mod_cast hu
        exact sub_nonneg.2 (inv_le_one_of_one_le₀ hv)
      · intro p hp
        have hpos : (0:ℝ)<p.totient := by exact_mod_cast Nat.totient_pos.2 (prime p hp).pos
        have hle : (p.totient:ℝ) ≤ p := by exact_mod_cast Nat.totient_le p
        apply le_trans _ (Real.one_sub_le_exp_neg _)
        rw [one_div]
        linarith [inv_anti₀ hpos hle]
    _ = Real.exp (-(∑ p∈P,1/(p:ℝ))) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
    _ < ε := by rw [←Real.exp_log hε];exact Real.exp_lt_exp.2 (by linarith)

/-- For every fixed nonzero shift the prime pairs separated by that shift are
negligible compared with X/log X. This uses only fixed-modulus prime distribution. -/
theorem shiftedPrimePairs_density_zero (hAP : PrimeClassAsymptotic) {h : ℕ} (hh : 0<h) :
    Tendsto (fun X : ℕ => ((shiftedPrimePairs h X).card:ℝ)*Real.log X/X) atTop (𝓝 0) := by
  classical
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    exact hc.trans_le (by positivity)
  · intro c hc
    obtain ⟨P,hP,hsmall⟩ := small_sieve_product h hh (by linarith : 0<c/3)
    let M := h+1+∑ p∈P,p
    have hsum (p : ℕ) (hp : p∈P) : p ≤ ∑ i∈P,i :=
      Finset.single_le_sum (f:=fun i:ℕ => i) (fun _ _ => Nat.zero_le _) hp
    have hbound (X : ℕ) : (shiftedPrimePairs h X).card ≤ M+(shiftedWheel h 1 P X).card := by
      apply (Finset.card_le_card (t:=Finset.range M ∪ shiftedWheel h 1 P X) ?_).trans
      · simpa using Finset.card_union_le (Finset.range M) (shiftedWheel h 1 P X)
      intro q hq
      obtain ⟨hqX,hprime⟩ := Finset.mem_filter.1 hq
      by_cases hqM : q<M
      · exact Finset.mem_union_left _ (Finset.mem_range.2 hqM)
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqX,Nat.modEq_one,?_⟩)
      intro p hp he
      have hpm := hsum p hp
      have hqh : h≤q := by dsimp [M] at hqM;omega
      have hdvd := (Nat.modEq_iff_dvd' hqh).1 he.symm
      rcases hprime.eq_one_or_self_of_dvd p hdvd with h1|h1
      · exact (hP p hp).1.ne_one h1
      · dsimp [M] at hqM
        omega
    have hlim := shiftedWheel_density hAP h P hP 1 (by decide) (Nat.coprime_one_right _) (fun p _ => Nat.coprime_one_left _)
    simp only [Nat.totient_one,Nat.cast_one,inv_one,one_mul] at hlim
    have hlog : Tendsto (fun X : ℕ => Real.log X/(X:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hM0 : Tendsto (fun X : ℕ => (M:ℝ)*(Real.log X/X)) atTop (𝓝 0) := by
      simpa using hlog.const_mul (M:ℝ)
    filter_upwards [hlim.eventually (gt_mem_nhds hsmall),hM0.eventually (gt_mem_nhds (by linarith : 0<c/3)),
      eventually_ge_atTop (1:ℕ)] with X hX hC hp
    have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
    have hw : 0 ≤ Real.log (X:ℝ)/X := by positivity
    have hi := mul_le_mul_of_nonneg_right (show ((shiftedPrimePairs h X).card:ℝ) ≤
      M+(shiftedWheel h 1 P X).card by exact_mod_cast hbound X) hw
    change ((shiftedWheel h 1 P X).card:ℝ)*Real.log X/X < c/3 at hX
    change (M:ℝ)*(Real.log X/X) < c/3 at hC
    rw [mul_div_assoc] at hX ⊢
    linarith only [hi,hX,hC,hc]

end A399669
#print axioms A399669.shiftedWheel_density

#print axioms A399669.shiftedPrimePairs_density_zero
