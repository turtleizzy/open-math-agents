import EnergySelbergSeries
import GapSelbergLoss
import TruncatedOptimalWeights

namespace A399669.GapSelberg
open Finset Real A399669.EnergySelberg MathlibNt.SieveTheory.LiuWeight

/-- Squaring the dimension-two Euler factors dominates their dimension-four
counterparts, prime by prime. -/
theorem euler_product_lower :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, c*(log ((Y:ℝ)+1))^2 ≤ ∏p∈Y.primesLE,(1+2/(p:ℝ)) := by
  obtain ⟨c,hc,h⟩ := EnergySelberg.euler_product_lower
  refine ⟨√c,Real.sqrt_pos.2 hc,?_⟩
  intro Y
  let P := Y.primesLE
  have sqle : (√c*(log ((Y:ℝ)+1))^2)^2 ≤ (∏p∈P,(1+2/(p:ℝ)))^2 := by
    rw [mul_pow,Real.sq_sqrt hc.le,←pow_mul,←Finset.prod_pow]
    apply (h Y).trans
    apply prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
    rw [show (4/(p:ℝ)) = 2*(2/(p:ℝ)) by ring]
    nlinarith [sq_nonneg (2/(p:ℝ))]
  exact (sq_le_sq₀ (by positivity) (prod_nonneg fun _ _ => by positivity)).1 sqle

/-- Every subset of the selected sieve primes with squarefree product at most
R contributes exactly its multiplicative weight to the cutoff denominator. -/
private theorem subsets_le_denominator (P : Finset ℕ) (R : ℕ) (S : BoundingSieve)
    (hP : ∀ p∈P,p.Prime ∧ p∣S.prodPrimes) :
    (∑ s∈truncatedSubsets P R,∏p∈s,S.selbergTerms p) ≤ truncatedSelbergDenominator S R := by
  classical
  let U := truncatedSubsets P R
  let f (s : Finset ℕ) := ∏p∈s,p
  have subsetP {s : Finset ℕ} (hs : s∈U) : s⊆P := mem_powerset.1 (mem_filter.1 hs).1
  have hfac {s : Finset ℕ} (hs : s∈U) : (f s).primeFactors=s :=
    Nat.primeFactors_prod fun p hp => (hP p (subsetP hs hp)).1
  have hdvd {s : Finset ℕ} (hs : s∈U) : f s ∣ S.prodPrimes := by
    have hsub : s ⊆ S.prodPrimes.primeFactors := fun p hp =>
      Nat.mem_primeFactors.2 ⟨(hP p (subsetP hs hp)).1,(hP p (subsetP hs hp)).2,S.prodPrimes_ne_zero⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have hmap : U.image f ⊆ truncatedSelbergCarrier S R := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.1 hd
    exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd hs,S.prodPrimes_ne_zero⟩,(mem_filter.1 hs).2⟩
  calc
    _ = ∑ s∈U,S.selbergTerms (f s) := sum_congr rfl fun s hs => by
      exact (S.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors (f s) s
        (by rw [hfac hs])).symm
    _ = ∑ d∈U.image f,S.selbergTerms d := (Finset.sum_image (fun s hs t ht he =>
      (hfac hs).symm.trans ((congrArg Nat.primeFactors he).trans (hfac ht)))).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmap fun d hd _ =>
      (S.selbergTerms_pos (Nat.mem_divisors.1 (mem_filter.1 hd).1).1).le

/-- A dimension-two denominator bound uniform in the gap and the sieve. Only
the primes up to Y not dividing h need to occur in the sieve product. -/
theorem denominator_lower :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ h : ℕ, 0<h → ∀ S : BoundingSieve,
      (∀ p∈Y.primesLE, ¬p∣h → p∣S.prodPrimes ∧ 2/(p:ℝ)≤S.selbergTerms p) →
      c*(log ((Y:ℝ)+1))^2/gapLoss h ≤ truncatedSelbergDenominator S (Y^16) := by
  obtain ⟨c,hc,hE⟩ := euler_product_lower
  refine ⟨c/2,by positivity,?_⟩
  intro Y hY h hh S hS
  let P := Y.primesLE \ h.primeFactors
  let E := Y.primesLE ∩ h.primeFactors
  have he : ∏p∈E,(1+2/(p:ℝ)) ≤ gapLoss h :=
    prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hsplit : (∏p∈P,(1+2/(p:ℝ)))*(∏p∈E,(1+2/(p:ℝ)))=∏p∈Y.primesLE,(1+2/(p:ℝ)) := by
    have hset : Y.primesLE \ E=P := by ext x;simp [E,P]
    rw [←hset,prod_sdiff (show E⊆Y.primesLE from inter_subset_left)]
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_gapLoss h)
  have hfull := (hE Y).trans (hsplit.ge.trans (mul_le_mul_of_nonneg_left he (prod_nonneg fun _ _ => by positivity)))
  have hok (p) (hp : p∈P) : p.Prime ∧ p∣S.prodPrimes ∧ 2/(p:ℝ)≤S.selbergTerms p := by
    obtain ⟨hy,hex⟩ := mem_sdiff.1 hp
    have pl := (Nat.mem_primesLE.1 hy).2
    exact ⟨pl,hS p hy (fun hd => hex (Nat.mem_primeFactors.2 ⟨pl,hd,hh.ne'⟩))⟩
  calc
    _ ≤ (∏p∈P,(1+2/(p:ℝ)))/2 := by
      rw [div_le_iff₀ hpos];linarith
    _ ≤ ∑ s∈truncatedSubsets P (Y^16),∏p∈s,2/(p:ℝ) :=
      EnergySelberg.half_product Y hY P sdiff_subset _ (fun _ => by positivity)
        (fun p _ => div_le_div_of_nonneg_right (by norm_num) (by positivity))
    _ ≤ ∑ s∈truncatedSubsets P (Y^16),∏p∈s,S.selbergTerms p :=
      sum_le_sum fun s hs => prod_le_prod (fun p _ => by positivity)
        (fun p hp => (hok p (mem_powerset.1 (mem_filter.1 hs).1 hp)).2.2)
    _ ≤ _ := subsets_le_denominator P _ S (fun p hp => ⟨(hok p hp).1,(hok p hp).2.1⟩)


/-- Averaging the reciprocal sieve denominators over a whole range of shifts
costs one bounded factor, uniformly in the sequence of bounding sieves. -/
theorem sum_inv_denominators_le :
    ∃ K : ℝ, 0<K ∧ ∀ Y : ℕ, 2≤Y → ∀ a : ℕ, 0<a → ∀ H : ℕ, ∀ S : ℕ → BoundingSieve,
      (∀ j∈Ioc 0 H,∀ p∈Y.primesLE, ¬p∣a*j →
        p∣(S j).prodPrimes ∧ 2/(p:ℝ)≤(S j).selbergTerms p) →
      (∑ j∈Ioc 0 H,(truncatedSelbergDenominator (S j) (Y^16))⁻¹) ≤
        K*gapLoss a*H/(log ((Y:ℝ)+1))^2 := by
  obtain ⟨c,hc,hden⟩ := denominator_lower
  obtain ⟨C,hC,haveg⟩ := average_scaled_gap_loss
  refine ⟨C/c,by positivity,?_⟩
  intro Y hY a ha H S hS
  let L := log ((Y:ℝ)+1)
  have hL : 0<L := log_pos (by linarith [show 0 < (Y:ℝ) by exact_mod_cast (show 0<Y by omega)])
  have hcl : 0<c*L^2 := by positivity
  have hlocal (j) (hj : j∈Ioc 0 H) :
      (truncatedSelbergDenominator (S j) (Y^16))⁻¹ ≤ gapLoss (a*j)/(c*L^2) := by
    have hR : 1≤Y^16 := Nat.one_le_pow _ _ (by omega)
    have hD := truncatedSelbergDenominator_pos (S j) hR
    have hg := lt_of_lt_of_le zero_lt_one (one_le_gapLoss (a*j))
    have hh := (div_le_iff₀ hg).1 (hden Y hY (a*j) (Nat.mul_pos ha (mem_Ioc.1 hj).1) (S j) (hS j hj))
    rw [←one_div,div_le_div_iff₀ hD hcl]
    simpa [L,mul_comm] using hh
  calc
    _ ≤ ∑ j∈Ioc 0 H,gapLoss (a*j)/(c*L^2) := sum_le_sum hlocal
    _ = (∑ j∈Ioc 0 H,gapLoss (a*j))/(c*L^2) := (sum_div ..).symm
    _ ≤ (gapLoss a*C*H)/(c*L^2) := div_le_div_of_nonneg_right (haveg a ha H) hcl.le
    _ = _ := by dsimp [L];ring

end A399669.GapSelberg
#print axioms A399669.GapSelberg.denominator_lower
#print axioms A399669.GapSelberg.sum_inv_denominators_le
