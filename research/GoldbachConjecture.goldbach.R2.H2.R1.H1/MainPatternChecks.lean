import MainPatternTable
import MainPatternPredicates

/-! Reflected column and base-sum conditions for a fixed cutoff interval. -/
namespace OMA.GoldbachMainTerm
open Finset

lemma patternWeight_eq {d : ℕ} (hd : d ≤ 1006) (L : ℕ) : patternWeight L d = bandCoeff L d := by
  simp [patternWeight,bandCoeff,(patternRow_correct hd).1]

lemma patternColumn_eq {U : ℕ} (hU : U ≤ 1006) (L b p : ℕ) (hp : 0 < p) :
    patternColumn L U b p =
    ∑ d ∈ (Icc 1 U).filter (fun d => d.Coprime b), divisorCharge (bandCoeff L d) d (patternOwner d) p := by
  have ho : ∀ d ∈ Icc 1 U, patternOwner d ∣ d := fun d hd =>
    (patternRow_correct ((mem_Icc.mp hd).2.trans hU)).2.1
  rw [patternColumn, ← primeColumn_eq _ _ _ _ _ hp ho]
  apply sum_congr rfl
  intro d hd
  rw [patternWeight_eq (((mem_Icc.mp (mem_filter.mp hd).1).2).trans hU)]

theorem region_certifies {n L U b K : ℕ} {M : ℤ} (hn : 0 < n) (hn' : n ≤ 100000000)
    (hL : L ≤ mainCut n) (hU : mainCut n ≤ U) (hmax : U ≤ 1006) (hb : b = n.gcd 30030)
    (h : RegionOK L U b K M) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  obtain ⟨hM,hsize,hbase,hcols⟩ := h
  have hbdiv : b ∣ n := hb ▸ Nat.gcd_dvd_left n _
  have hsize' : n < b*17*19^K := by
    rcases hsize with h | h
    · have h0 := cutoff_controls_input hn
      change n^3 < (mainCut n+1)^8 at h0
      have h1 : (mainCut n+1)^8 ≤ (U+1)^8 := by gcongr
      by_contra! hbad
      have h2 : (b*17*19^K)^3 ≤ n^3 := by gcongr
      omega
    · omega
  have hsq : Squarefree b := by
    have h3 : Squarefree 30030 := by decide +kernel
    exact Squarefree.squarefree_of_dvd (hb ▸ Nat.gcd_dvd_right n _) h3
  have hmin : ∀ p ∈ n.primeFactors \ b.primeFactors, 17 ≤ p := by
    rw [hb]
    exact residual_ge_seventeen
  apply main_term_of_band hn hbdiv hL hU patternOwner (fun d hd =>
    (patternRow_correct ((mem_Icc.mp hd).2.trans hmax)).2.1) M hM
    (residual_count_refined hn hbdiv hsq hmin hsize')
  · intro p hp
    have hp17 := hmin p hp
    rw [← patternColumn_eq hmax L b p (by omega)]
    by_cases hpU : p ≤ U
    · have hprime := (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
      have hpidx : p ∈ List.range (U+1) := List.mem_range.mpr (by omega)
      have hcol := List.all_eq_true.mp hcols p hpidx
      simpa [hp17,(patternRow_correct (hpU.trans hmax)).2.2,hprime] using hcol
    · simpa [patternColumn,primeColumn,Nat.div_eq_of_lt (by omega : U < p)] using hM
  · change 160000 + (K : ℤ)*M < _
    unfold patternBase at hbase
    rw [← sum_filter] at hbase
    convert hbase using 2 with d hd
    exact (patternWeight_eq ((mem_Icc.mp (mem_filter.mp hd).1).2.trans hmax) L).symm

end OMA.GoldbachMainTerm

#print axioms OMA.GoldbachMainTerm.region_certifies
