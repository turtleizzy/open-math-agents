import UniformAllTargets
import UniformFirstBaseFree
import UniformDenominatorMeaning

/-! Prime-denominator solutions to the three-cubes equation in every reduced
progression. The analytic input is the translated binary-cubic prime-values
theorem of Heath-Brown and Moroz. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath PrimeDenominatorClasses

/-- Every admissible target has arbitrarily large prime reduced denominators
in each reduced residue class. -/
theorem all_targets (primeValues : TranslatedPrimeValues)
    {n : ℤ} (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) {M : ℕ} (hM : M≠0)
    {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) : Conclusion n M r L :=
  all_targets_of_base primeValues UniformProjection.first_base_free hn hM hr L

/-- The modulus-nine condition characterizes precisely the targets represented
by rational points with arbitrarily large reduced prime denominators in all
reduced residue classes. -/
theorem all_progressions_iff_admissible (primeValues : TranslatedPrimeValues) (n : ℤ) :
    (∀ M : ℕ, M≠0 → ∀ r : ℤ, IsCoprime (M:ℤ) r → ∀ L, Conclusion n M r L) ↔
    ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  constructor
  · intro h
    exact admissible_of_large_prime (by decide : 3≤3) (h 1 (by decide) 1 (by exact ⟨1,0,by norm_num⟩) 3)
  · exact fun good _ hM _ hr L => all_targets primeValues good hM hr L

/-- Each displayed rational point has least positive common denominator p,
expressed by the stronger universal characterization of the integer scalars
clearing all three coordinates. -/
theorem among_rational_points (primeValues : TranslatedPrimeValues)
    {n : ℤ} (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) {M : ℕ} (hM : M≠0)
    {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ (p : ℕ) (v : Fin 3 → ℚ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧
      v 0^3+v 1^3+v 2^3=(n:ℚ) ∧
      ∀ d : ℤ, (∀ i : Fin 3, ∃ z : ℤ, (d:ℚ)*v i=z) ↔ (p:ℤ)∣d :=
  rational_denominator (all_targets primeValues hn hM hr L)

/-- For 114 each reduced progression contains arbitrarily large reduced
prime denominators, under the named analytic theorem. -/
theorem prime_denominators_114 (primeValues : TranslatedPrimeValues)
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    Conclusion 114 M r L := all_targets primeValues (by decide) hm hr L

/-- The center already gives a nontrivial reduced denominator coprime to
any prescribed M, with every coordinate individually in lowest terms. -/
theorem finite_avoidance {n : ℤ} (nz : n≠0) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (M : ℕ) (hm : M≠0) :
    ∃ (D : ℤ) (A : Fin 3 → ℤ), 1<D.natAbs ∧ IsCoprime (M:ℤ) D ∧
      A 0^3+A 1^3+A 2^3=n*D^3 ∧ ∀ i, IsCoprime D (A i) := by
  obtain ⟨P,g,on,hd,cop,_,_,_,_,_,units,_⟩ :=
    centers_of_base UniformProjection.first_base_free n nz hn M hm 1 ⟨0,1,by ring⟩
  exact ⟨P 3,fun i => P i.castSucc,hd,cop.of_mul_left_right,on,units⟩

/-- No binary-cubic prime-values assumption is needed for the finite-set
denominator avoidance assertion at 114. -/
theorem finite_primes_114 (S : Finset ℕ) (hs : ∀ p∈S, p.Prime) :
    ∃ (D : ℤ) (A : Fin 3 → ℤ), 1<D.natAbs ∧ (∀ p∈S, ¬(p:ℤ)∣D) ∧
      A 0^3+A 1^3+A 2^3=114*D^3 ∧ ∀ i, IsCoprime D (A i) := by
  let M : ℕ := ∏ p ∈ S, p
  have hm : M≠0 := Finset.prod_ne_zero_iff.2 (fun p mem => (hs p mem).ne_zero)
  obtain ⟨D,A,hD,cop,eq,un⟩ := finite_avoidance (by decide : (114:ℤ)≠0) (by decide) M hm
  refine ⟨D,A,hD,fun p mem dv => ?_,eq,un⟩
  have pm : p∣M := Finset.dvd_prod_of_mem (fun x : ℕ => x) mem
  obtain ⟨a,b,bez⟩ := cop
  have pz : (p:ℤ)∣(M:ℤ) := by exact_mod_cast pm
  have one : (p:ℤ)∣1 := bez ▸ dvd_add (dvd_mul_of_dvd_right pz _) (dvd_mul_of_dvd_right dv _)
  exact (hs p mem).not_dvd_one (by exact_mod_cast one)

#print axioms prime_denominators_114
#print axioms finite_avoidance
#print axioms finite_primes_114
#print axioms all_targets
#print axioms all_progressions_iff_admissible
#print axioms among_rational_points
end ThreeCubesResearch.UniformPrimeProgressions
