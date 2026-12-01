import PeakAmplification
import PairResidueProduct

namespace A399669
open Filter Topology

theorem peakRefinement : PeakRefinement := by
  intro m a p hm hp hn
  have hpm : p.Coprime (2*m) := hp.coprime_iff_not_dvd.2 hn
  let b := (Nat.chineseRemainder (Nat.coprime_mul_iff_right.1 hpm).2.symm a (p-1):ℕ)
  have ha : b ≡ a [MOD m] := (Nat.chineseRemainder _ a (p-1)).property.1
  have hb : b ≡ p-1 [MOD p] := (Nat.chineseRemainder _ a (p-1)).property.2
  have hbp : p ∣ b+1 := by
    apply Nat.modEq_zero_iff_dvd.1
    have hh := hb.add_right 1
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    exact hh.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  have hd : p ∣ 2*b+2 := by
    rw [show 2*b+2=2*(b+1) by ring]
    exact hbp.trans (dvd_mul_left ..)
  refine ⟨b,ha,?_⟩
  rw [meanCoefficient,meanCoefficient,pairResidues_card_lift hm hp hn ha hd,
    ←Nat.mul_assoc 2 m p,Nat.totient_mul hpm.symm,Nat.totient_prime hp]
  have h1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp' : (0:ℝ)<p-1 := by linarith
  have ht' : 0 < (2*m).totient := Nat.totient_pos.2 (by omega)
  have ht : (0:ℝ)<(2*m).totient := by exact_mod_cast ht'
  have hc : 0≤((pairResidues m a).card:ℝ) := by positivity
  push_cast [Nat.cast_sub hp.one_lt.le]
  have hbase : (1+(1:ℝ)/p) ≤ p/(p-1) := by
    rw [le_div_iff₀ hp']
    field_simp
    linarith
  calc
    _ ≤ ((m:ℝ)*((pairResidues m a).card*(2*((2*m).totient:ℝ)⁻¹^2)))*(p/(p-1)) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = _ := by field_simp

/-- In every fixed index progression, every prescribed multiple of X/(log X)²
is exceeded at least d(A,L,m,a) X/log X times, for all sufficiently large X. -/
theorem many_arbitrarily_large_peaks (L m a : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (richAbove L m a X (A*X/(Real.log X)^2)).card :=
  many_peaks_of_refinement peakRefinement L m a hm A hA

/-- The arbitrarily large multiplier conclusion with all A399669 predicates expanded. -/
theorem source_arbitrarily_large_peaks (m a : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0≤A) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (((Finset.range (X+1)).filter fun n =>
        1<n ∧ n ≡ a [MOD m] ∧ A*X/(Real.log X)^2 <
          (((Finset.range (2*n)).filter fun p => p.Prime ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime).card:ℝ)).card:ℝ) := by
  simpa only [richAbove,newAcross_one,counts] using many_arbitrarily_large_peaks 1 m a hm A hA

end A399669
#print axioms A399669.peakRefinement
#print axioms A399669.many_arbitrarily_large_peaks
#print axioms A399669.source_arbitrarily_large_peaks
