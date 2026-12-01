import PrimeDivisorCorrection
import BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum
import BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerError
import BombieriVinogradov.Proof.WeightedBombieriVinogradov.AverageMonotonicity

namespace OMA.GoldbachProgression.BV

open BombieriVinogradov BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion

def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

def moduli (n : ℕ) := (Finset.Icc 1 (cutoff n)).filter (fun d => Nat.Coprime d n)

noncomputable def weight (d : ℕ) : ℝ := |(ArithmeticFunction.moebius d : ℝ)| * Real.log d

noncomputable def projectError (n : ℕ) : ℝ :=
  ∑ d ∈ moduli n, weight d * |coprimeTheta n d - (n : ℝ) / d.totient|

private theorem weight_bounds {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    0 ≤ weight d ∧ weight d ≤ Real.log n := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  unfold weight
  constructor
  · exact mul_nonneg (abs_nonneg _) (Real.log_nonneg h1)
  · calc
      _ ≤ 1 * Real.log d := mul_le_mul_of_nonneg_right hμ (Real.log_nonneg h1)
      _ ≤ Real.log n := by rw [one_mul]; exact Real.log_le_log (by linarith) (by exact_mod_cast hdn)

private theorem finite_center {n d : ℕ} (hcop : d.Coprime n) :
    |psiProgression n d (n : ZMod d) - psiGlobal n / (d.totient : ℝ)| ≤
      maximalWeightedDiscrepancy n d := by
  let u := ZMod.unitOfCoprime n hcop.symm
  let y : Fin (⌊(n:ℝ)⌋₊+1) := ⟨n, by simp⟩
  let f (u : (ZMod d)ˣ) (y : Fin (⌊(n:ℝ)⌋₊+1)) :=
    |psiProgression y.val d u.val - psiGlobal y.val / (d.totient : ℝ)|
  have h1 := le_ciSup (Set.finite_range (f u)).bddAbove y
  have h2 := le_ciSup (Set.finite_range (fun v => ⨆ z, f v z)).bddAbove u
  simpa only [f, u, y, ZMod.coe_unitOfCoprime, maximalWeightedDiscrepancy] using h1.trans h2

private theorem fullTheta_eq {n d : ℕ} (hn : 4 ≤ n) (he : Even n) (hd : 2 ≤ d) :
    fullTheta n d = thetaProgressionNat n d (n : ZMod d) := by
  unfold fullTheta thetaProgressionNat
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, ZMod.natCast_eq_natCast_iff]
  constructor
  · rintro ⟨⟨h1, hpn⟩, hp, hdiv⟩
    exact ⟨⟨h1, by omega⟩, hp, (Nat.modEq_iff_dvd' (by omega : p ≤ n)).2 hdiv⟩
  · rintro ⟨⟨h1, hpn⟩, hp, hm⟩
    have hpne : p ≠ n := by
      rintro rfl
      have := (Nat.dvd_prime hp).mp (even_iff_two_dvd.mp he)
      omega
    have hdiv := (Nat.modEq_iff_dvd' hpn).1 hm
    have hlt := Nat.le_of_dvd (by omega : 0 < n-p) hdiv
    exact ⟨⟨h1, by omega⟩, hp, hdiv⟩

/-- Separate the reduced-class centered discrepancy from prime powers, the
global prime number theorem error, and the primes removed by the project. -/
theorem project_error_le {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    projectError n ≤ Real.log n * (averageWeightedDiscrepancy n (cutoff n) +
      (cutoff n : ℝ) * (2 * Real.sqrt n * Real.log n + Real.log n) +
      |psiGlobal n - (n : ℝ)| * (1 + Real.log n)^2) := by
  classical
  let S := moduli n
  let D := cutoff n
  let L := Real.log (n : ℝ)
  let G := |psiGlobal n - (n : ℝ)|
  let P := 2 * Real.sqrt n * L
  have hDN : D ≤ n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hG : 0 ≤ G := abs_nonneg _
  have hsub : S ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
  have hcard : (S.card : ℝ) ≤ D := by
    exact_mod_cast (show S.card ≤ D by simpa using Finset.card_le_card hsub)
  have hwt {d : ℕ} (hd : d ∈ S) : 0 ≤ weight d ∧ weight d ≤ L :=
    weight_bounds (Finset.mem_Icc.mp (hsub hd)).1 ((Finset.mem_Icc.mp (hsub hd)).2.trans hDN)
  have hcor := weighted_theta_error hn he S weight (fun d => (n:ℝ) / d.totient)
    (fun _ hd => (hwt hd).1)
  have hw : (∑ d ∈ S, weight d) ≤ D * L := by
    calc
      _ ≤ ∑ _ ∈ S, L := Finset.sum_le_sum fun _ hd => (hwt hd).2
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcard hL
  have hpoint {d : ℕ} (hd : d ∈ S) :
      weight d * |fullTheta n d - (n:ℝ)/d.totient| ≤
      L * (maximalWeightedDiscrepancy n d + P + G * (1 / (d.totient:ℝ))) := by
    have hmax := maximalWeightedDiscrepancy_nonneg (n:ℝ) d
    have ht0 : (0:ℝ) ≤ d.totient := by positivity
    have hnon : 0 ≤ maximalWeightedDiscrepancy n d + P + G * (1 / (d.totient:ℝ)) := by positivity
    by_cases hd1 : d=1
    · subst d
      simpa [weight] using mul_nonneg hL hnon
    have hd2 : 2 ≤ d := by have := (Finset.mem_Icc.mp (hsub hd)).1; omega
    rw [fullTheta_eq hn he hd2]
    let T := thetaProgressionNat n d (n:ZMod d)
    let Ψ := psiProgression n d (n:ZMod d)
    have ht := (progression_primePower_error_bounds n d (n:ZMod d)).1
    have hPP := progression_primePower_error_le (N:=n) (q:=d) (n:ZMod d) (by omega)
    have hb := finite_center (Finset.mem_filter.mp hd).2
    have htriangle : |T - (n:ℝ)/d.totient| ≤
        |T-Ψ| + |Ψ - psiGlobal n/d.totient| + |psiGlobal n/d.totient - (n:ℝ)/d.totient| := by
      grw [abs_sub_le _ Ψ _, abs_sub_le Ψ (psiGlobal n/d.totient) ((n:ℝ)/d.totient)]
      ring_nf
      exact le_rfl
    have hpp' : |T-Ψ| ≤ P := by
      rw [abs_sub_comm, abs_of_nonneg ht]
      exact hPP
    have heq : |psiGlobal n/d.totient - (n:ℝ)/d.totient| = G * (1 / (d.totient:ℝ)) := by
      rw [← sub_div, abs_div, abs_of_nonneg ht0, div_eq_mul_one_div (|psiGlobal n - (n:ℝ)|)]
    rw [heq] at htriangle
    apply mul_le_mul (hwt hd).2 _ (abs_nonneg _) hL
    change |T-(n:ℝ)/d.totient| ≤ _
    refine htriangle.trans ?_
    dsimp only [Ψ]
    linarith
  have hsum := Finset.sum_le_sum (fun d hd => hpoint hd)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum S (fun d => 1 / (d.totient:ℝ)) G] at hsum
  have havg : (∑ d ∈ S, maximalWeightedDiscrepancy n d) ≤ averageWeightedDiscrepancy n D :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => maximalWeightedDiscrepancy_nonneg n d)
  have hphi : (∑ d ∈ S, 1 / (d.totient:ℝ)) ≤ (1 + L)^2 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)).trans
    apply (sum_one_div_totient_le_one_add_log_sq D).trans
    by_cases hz : D=0
    · simp only [hz, Nat.cast_zero, Real.log_zero, add_zero, one_pow]; nlinarith [sq_nonneg L]
    · have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<D) (by exact_mod_cast hDN : (D:ℝ)≤n)
      have := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz : (1:ℝ)≤D)
      dsimp [L]; nlinarith
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  change projectError n ≤ L * (averageWeightedDiscrepancy n D + (D:ℝ)*(P+L) + G*(1+L)^2)
  calc
    _ ≤ _ := hcor
    _ ≤ L * ((∑ d ∈ S, maximalWeightedDiscrepancy n d) + S.card*P +
          G*(∑ d ∈ S, 1/(d.totient:ℝ))) + (D*L)*L :=
      add_le_add hsum (mul_le_mul_of_nonneg_right hw hL)
    _ ≤ L * (averageWeightedDiscrepancy n D + D*P + G*(1+L)^2) + (D*L)*L := by gcongr
    _ = _ := by ring

#print axioms project_error_le

end OMA.GoldbachProgression.BV
