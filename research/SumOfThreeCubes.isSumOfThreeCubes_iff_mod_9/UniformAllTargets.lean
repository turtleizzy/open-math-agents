import UniformSeedCenter
import UniformSeedNine
import UniformSeedUnit

/-! Prime denominators in every reduced progression for each admissible
target. This module composes the integral center construction and the
two 3-adic seed choices. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open UniformAssembly UniformProjection PrimeDenominatorClasses

theorem centers_of_base (base : ∀ j : Fin 14, ∀ x : ℂ, ∃ i, first j x i≠0)
    (t : ℤ) (ht : t≠0) (admissible : ¬(t≡4 [ZMOD 9] ∨ t≡5 [ZMOD 9]))
    (m : ℕ) (hm : m≠0) (e : ℤ) (he : IsCoprime (6*(m:ℤ)) e) : HasLocalCenter t m e := by
  have h3 : ¬(3:ℤ)∣e := by
    obtain ⟨x,y,bez⟩ := he
    intro h
    have cast := congrArg (Int.castRingHom (ZMod 3)) bez
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 h
    have z6 : (6:ZMod 3)=0 := by decide
    simpa [z,z6] using cast
  have seed : Nonempty (SeedData t e) := by
    by_cases h : (9:ℤ)∣t
    · exact seed_of_nine ht h h3
    · have a4 : t%9≠4 := fun eq => admissible (Or.inl (show t≡4 [ZMOD 9] from eq))
      have a5 : t%9≠5 := fun eq => admissible (Or.inr (show t≡5 [ZMOD 9] from eq))
      obtain ⟨D⟩ := ThreeAdicEndpointTransfer.select ⟨a4,a5⟩ h h3
      exact seed_of_selected ht D
  obtain ⟨D⟩ := seed
  exact center D ht hm he (base D.j)

theorem all_targets_of_base (pv : TranslatedPrimeValues)
    (base : ∀ j : Fin 14, ∀ x : ℂ, ∃ i, first j x i≠0)
    {n : ℤ} (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) {M : ℕ} (hM : M≠0)
    {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) : Conclusion n M r L :=
  all_targets_of_local_centers pv (centers_of_base base) hn hM hr L

#print axioms centers_of_base
#print axioms all_targets_of_base
end ThreeCubesResearch.UniformPrimeProgressions
