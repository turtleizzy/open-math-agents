import DensityPeriodMean
import DensityRows

namespace SomuTran.Density
open Filter Topology

/-- At an integer representative, the product of local weights is precisely
the reciprocal of the abundance inflation supplied by the selected primes. -/
lemma periodWeight_eq_ratio {s : ℕ} (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2) (n : ℕ) :
    periodWeight s P n = ((∏ p∈goodSubset s n P,p : ℕ):ℝ) /
      ((∏ p∈goodSubset s n P,(p+1) : ℕ):ℝ) := by
  classical
  push_cast
  rw [← Finset.prod_div_distrib]
  unfold periodWeight goodSubset
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  have h := hP p hp
  have he : Good s n p ↔ splitAt s p (n:ZMod p) := by
    exact ⟨fun H => H.2.2.2,fun H => ⟨h.1,h.2.1,h.2.2,H⟩⟩
  unfold localWeight
  rw [he]

/-- For any required inflation T, all but an arbitrarily small fraction of one
finite CRT period meet it. Markov's inequality is applied to the reciprocal
inflation, whose mean factors over the primes. -/
theorem period_certificates {s : ℕ} (hs : 4 ≤ s) : PeriodCertificates s := by
  classical
  intro ε hε T hT
  let L := 6*Real.log ((T:ℝ)/ε)
  obtain ⟨P,hP,hmass⟩ := large_prime_mass (s+1) L
  have helig (p) (hp : p∈P) : p.Prime ∧ 5 ≤ p ∧ ¬p ∣ s-2 := by
    obtain ⟨hpr,hp'⟩ := hP p hp
    exact ⟨hpr,by omega, fun h => (by omega : ¬p ≤ s-2) (Nat.le_of_dvd (by omega) h)⟩
  let W := ∏ p∈P,p
  have hW : 0 < W := Finset.prod_pos fun p hp => (hP p hp).1.pos
  let A := (Finset.range W).filter fun n => 1 < (T:ℝ)*periodWeight s P n
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hnon (n : ℕ) : 0 ≤ (T:ℝ)*periodWeight s P n :=
    mul_nonneg ht.le (Finset.prod_nonneg (fun p hp => (localWeight_pos s p (hP p hp).1.pos _).le))
  have hsum : (A.card:ℝ) ≤ (T:ℝ)*(∑ n∈Finset.range W,periodWeight s P n) := calc
    _ = ∑ _n ∈ A,(1:ℝ) := by simp
    _ ≤ ∑ n∈A,(T:ℝ)*periodWeight s P n :=
      Finset.sum_le_sum fun _ hn => (Finset.mem_filter.mp hn).2.le
    _ ≤ ∑ n∈Finset.range W,(T:ℝ)*periodWeight s P n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun n _ _ => hnon n
    _ = _ := (Finset.mul_sum ..).symm
  have he : Real.exp (-L/6)= ε/T := by
    rw [show -L/6 = -Real.log ((T:ℝ)/ε) by dsimp [L]; ring,
      Real.exp_neg,Real.exp_log (div_pos ht hε),inv_div]
  have hdec : Real.exp (-(∑ p∈P,1/(p:ℝ))/6) ≤ ε/T := by
    rw [← he,Real.exp_le_exp]; linarith
  refine ⟨P,W,A,hW,fun p hp => Finset.dvd_prod_of_mem id hp,?_,?_⟩
  · calc
      (A.card:ℝ) ≤ _ := hsum
      _ ≤ (T:ℝ)*((W:ℝ)*Real.exp (-(∑ p∈P,1/(p:ℝ))/6)) :=
        mul_le_mul_of_nonneg_left (period_mean P helig) ht.le
      _ ≤ (T:ℝ)*((W:ℝ)*(ε/T)) := by gcongr
      _ = ε*W := by field_simp
  · intro r hr hn
    have hb : (T:ℝ)*periodWeight s P r ≤ 1 := by
      by_contra! hh
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hh⟩)
    rw [periodWeight_eq_ratio P helig,mul_div_assoc'] at hb
    have hd : (0:ℝ) < ((∏ p∈goodSubset s r P,(p+1):ℕ):ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p (_ : p∈goodSubset s r P) => Nat.zero_lt_succ p)
    have hb' := (div_le_iff₀ hd).mp hb
    rw [one_mul] at hb'
    exact_mod_cast hb'

/-- For every fixed multiplicity, almost all positive integers have that many
distinct ordinary polygonal indices in every admissible family. -/
theorem multiplicity_density_one {s : ℕ} (hs : 4 ≤ s) (h0 : s%12 ≠ 0)
    (h4 : s%12 ≠ 4) (K : ℕ) :
    Tendsto (fun X : ℕ => (propCount (ManyRepresentations s K) X:ℝ)/X) atTop (𝓝 1) :=
  density_many_of_periods hs h0 h4 (period_certificates hs) K

/-- Exact classification for density one of practical plus one ordinary s-gonal
number. The exceptional set in an admissible family may still be infinite. -/
theorem representation_density_one_iff {s : ℕ} (hs : 4 ≤ s) :
    Tendsto (fun X : ℕ => ((representedBelow s X).card:ℝ)/X) atTop (𝓝 1) ↔
      s%12 ≠ 0 ∧ s%12 ≠ 4 :=
  density_classification_of_periods hs (fun _ _ => period_certificates hs)

end SomuTran.Density

#print axioms SomuTran.Density.period_certificates
#print axioms SomuTran.Density.multiplicity_density_one
#print axioms SomuTran.Density.representation_density_one_iff
