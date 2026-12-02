import CubicValueCRT
import PrimeFamilies114

/-! At three and seven the choice of tangent family matters. The table
chooses a family and a parameter pair for each simultaneous residue.
An entry at a prime is used only for targets that are units there. -/
namespace ThreeCubesResearch.PrimeClasses114

open CubicPath CubicValueCRT PrimeFamilies114

private def baseWitness : Fin 63 → Fin 9 × ℤ × ℤ :=
  ![(0, 0, 0), (0, -1, 1), (5, -1, -1), (7, -1, 0), (7, 1, 0),
    (8, 1, 0), (0, -1, 0), (4, -1, 0), (0, 1, 0), (8, -1, 0),
    (1, -1, -1), (4, 1, -1), (2, -1, 0), (6, -1, 0), (7, -1, 0),
    (0, 0, -1), (5, 1, -1), (1, 1, 0), (1, -1, 0), (2, 1, -1),
    (3, -1, 0), (0, 0, 0), (6, -1, 1), (8, -2, 0), (7, -1, 0),
    (4, -1, 0), (2, -1, 0), (0, -1, 0), (0, -1, 0), (3, -1, 1),
    (8, -1, 0), (7, -2, 0), (7, 2, 0), (2, -1, 0), (3, 1, -1),
    (2, -1, 0), (0, 0, -1), (2, 1, 0), (4, 1, 0), (1, -1, 0),
    (8, 2, 0), (6, 1, -1), (0, 0, 0), (3, 1, 0), (2, -1, -1),
    (7, -1, 0), (1, -1, 0), (5, -1, 1), (0, -1, 0), (6, -1, 0),
    (6, 1, 0), (8, -1, 0), (4, -1, -1), (1, 1, -1), (2, -1, 0),
    (0, -1, 0), (3, -1, 0), (0, 0, -1), (8, -1, 0), (7, -1, 0),
    (1, -1, 0), (5, 1, 1), (0, 1, -1)]

private theorem check_base (s : Fin 63) :
    let w := baseWitness s
    let t := value (family w.1) w.2.1 w.2.2
    (s.val % 3 ≠ 0 → (9:ℤ)∣(s.val:ℤ)-t) ∧
      (s.val % 7 ≠ 0 → (7:ℤ)∣(s.val:ℤ)-t) := by
  revert s
  decide +kernel

theorem exceptional_primes (r : ℤ) :
    ∃ i : Fin 9, (¬(3:ℤ)∣r → Represents (family i) r 9) ∧
      (¬(7:ℤ)∣r → Represents (family i) r 7) := by
  let s : Fin 63 := ⟨(r%63).toNat,by omega⟩
  have hs : (s.val:ℤ)=r%63 := by dsimp [s]; omega
  have h9 : (9:ℤ)∣r-(s.val:ℤ) := by omega
  have h7 : (7:ℤ)∣r-(s.val:ℤ) := by omega
  obtain ⟨h3,h7'⟩ := check_base s
  let w := baseWitness s
  refine ⟨w.1,?_,?_⟩
  · intro h
    have small := h3 (by omega)
    refine ⟨w.2.1,w.2.2,?_⟩
    change (9:ℤ)∣r-value (family (baseWitness s).1) (baseWitness s).2.1 (baseWitness s).2.2
    obtain ⟨a,ha⟩ := h9
    obtain ⟨b,hb⟩ := small
    exact ⟨a+b,by linear_combination ha+hb⟩
  · intro h
    have small := h7' (by omega)
    refine ⟨w.2.1,w.2.2,?_⟩
    change (7:ℤ)∣r-value (family (baseWitness s).1) (baseWitness s).2.1 (baseWitness s).2.2
    obtain ⟨a,ha⟩ := h7
    obtain ⟨b,hb⟩ := small
    exact ⟨a+b,by linear_combination ha+hb⟩

/-- Every invertible class for a modulus supported at three and seven
contains arbitrarily large prime twists of 114 represented by three
integer cubes, under the translated binary-cubic prime-values theorem. -/
theorem at_three_seven (pv : PrimeDenominatorClasses.TranslatedPrimeValues)
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r)
    (support : ∀ p : ℕ, p.Prime → p∣M → p=3 ∨ p=7) (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ SumOfThreeCubes.IsSumOfThreeCubes ((p:ℤ)^3*114) := by
  obtain ⟨i,h3,h7⟩ := exceptional_primes r
  apply in_progression pv (certified i) hm hr _ L
  intro p hp hd
  have prime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have hunit : ¬(p:ℤ)∣r := fun h => prime.not_isUnit (hr.isUnit_of_dvd' (by exact_mod_cast hd) h)
  rcases support p hp hd with rfl | rfl
  · exact h3 hunit
  · exact h7 hunit

end ThreeCubesResearch.PrimeClasses114
