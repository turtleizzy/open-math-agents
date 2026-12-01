import EnergySelbergSeries
import TruncatedOptimalWeights

namespace A399669.EnergySelberg
open Finset MathlibNt.SieveTheory.LiuWeight

/-- The project cutoff denominator on a primorial is exactly the corresponding
squarefree subset sum. This identity also allows sieve weights depending on Y. -/
theorem denominator_eq_subsets {Y : ℕ} (S : BoundingSieve) (hS : S.prodPrimes = primorial Y) (R : ℕ) :
    truncatedSelbergDenominator S R =
      ∑ s∈truncatedSubsets Y.primesLE R,∏p∈s,S.selbergTerms p := by
  classical
  symm
  let U := truncatedSubsets Y.primesLE R
  have primeU {s : Finset ℕ} (hs : s∈U) (p) (hp : p∈s) : p.Prime :=
    (Nat.mem_primesLE.1 (mem_powerset.1 (mem_filter.1 hs).1 hp)).2
  have dvdU {s : Finset ℕ} (hs : s∈U) : (∏p∈s,p) ∣ S.prodPrimes := by
    rw [hS,primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.1 (mem_filter.1 hs).1)
  refine Finset.sum_bij' (fun s _ => ∏p∈s,p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvdU hs,S.prodPrimes_ne_zero⟩,(mem_filter.1 hs).2⟩
  · intro d hd
    obtain ⟨hdS,hcut⟩ := mem_filter.1 hd
    have hdvd := (Nat.mem_divisors.1 hdS).1
    have hsf := S.squarefree_of_dvd_prodPrimes hdvd
    refine mem_filter.2 ⟨mem_powerset.2 ?_,?_⟩
    · have hin := Nat.primeFactors_mono hdvd S.prodPrimes_ne_zero
      simpa [hS,primeFactors_primorial] using hin
    · rwa [Nat.prod_primeFactors_of_squarefree hsf]
  · exact fun s hs => Nat.primeFactors_prod (primeU hs)
  · exact fun d hd => Nat.prod_primeFactors_of_squarefree (S.squarefree_of_mem_divisors_prodPrimes (mem_filter.1 hd).1)
  · intro s hs
    have he := S.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors (∏p∈s,p) s
      (by rw [Nat.primeFactors_prod (primeU hs)])
    exact he.symm

/-- The uniform fourth-power lower bound required by the four-form energy sieve. -/
theorem denominator_lower :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ S : BoundingSieve,
      S.prodPrimes = primorial Y →
      (∀ p∈Y.primesLE,4/(p:ℝ) ≤ S.selbergTerms p) →
      c*(Real.log ((Y:ℝ)+1))^4 ≤ truncatedSelbergDenominator S (Y^16) := by
  obtain ⟨c,hc,h⟩ := subset_series_lower ∅
  refine ⟨c,hc,?_⟩
  intro Y hY S hS hw
  rw [denominator_eq_subsets S hS]
  simpa using h Y hY S.selbergTerms (by simpa using hw)


/-- The same cutoff estimate tolerates fixed excluded primes and any fixed
nonnegative reciprocal-square perturbation of the local dimension. -/
theorem denominator_lower_with_error (bad : Finset ℕ) (C : ℝ) (hC : 0≤C) :
    ∃ c : ℝ, 0<c ∧ ∀ Y : ℕ, 2≤Y → ∀ S : BoundingSieve,
      S.prodPrimes = primorial Y →
      (∀ p∈Y.primesLE \ bad,4/(p:ℝ)-C/(p:ℝ)^2 ≤ S.selbergTerms p) →
      c*(Real.log ((Y:ℝ)+1))^4 ≤ truncatedSelbergDenominator S (Y^16) := by
  obtain ⟨c,hc,h⟩ := subset_series_lower_with_error bad C hC
  refine ⟨c,hc,?_⟩
  intro Y hY S hS hg
  have hn p (hp : p∈Y.primesLE) : 0 ≤ S.selbergTerms p := by
    apply (S.selbergTerms_pos ?_).le
    rw [hS,primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem _ hp
  rw [denominator_eq_subsets S hS]
  apply (h Y hY S.selbergTerms (fun p hp => ⟨hn p (mem_sdiff.1 hp).1,hg p hp⟩)).trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨hsP,hsR⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨mem_powerset.2 ((mem_powerset.1 hsP).trans sdiff_subset),hsR⟩
  · exact fun s hs _ => prod_nonneg fun p hp => hn p (mem_powerset.1 (mem_filter.1 hs).1 hp)

end A399669.EnergySelberg
#print axioms A399669.EnergySelberg.denominator_lower
#print axioms A399669.EnergySelberg.denominator_lower_with_error
