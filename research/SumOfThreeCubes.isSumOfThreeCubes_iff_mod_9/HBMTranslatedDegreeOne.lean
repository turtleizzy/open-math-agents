import HBMTranslatedLocalDensity
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Identification of the root count in a local sieve factor with the number
of primes of residual degree one, outside the conductor of the chosen generator.
Distinct roots count once, even at a ramified prime. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedDegreeOne
open Algebra Polynomial NumberField RingOfIntegers UniqueFactorizationMonoid
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

private abbrev red (θ : 𝓞 K) (p : ℕ) := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))

private theorem red_monic (θ : 𝓞 K) : (red θ p).Monic :=
  (minpoly.monic θ.isIntegral).map _

noncomputable def root_factors (θ : 𝓞 K) :
    {t : ZMod p // (red θ p).IsRoot t} ≃
      {Q : monicFactorsMod θ p // Q.1.natDegree=1} := by
  classical
  have hn : red θ p ≠ 0 := (red_monic θ).ne_zero
  let F (v : {t : ZMod p // (red θ p).IsRoot t}) :
      {Q : monicFactorsMod θ p // Q.1.natDegree=1} :=
    ⟨⟨X-C v.1,Multiset.mem_toFinset.2 ((Polynomial.mem_normalizedFactors_iff hn).2
      ⟨irreducible_X_sub_C _,monic_X_sub_C _,dvd_iff_isRoot.2 v.2⟩)⟩,natDegree_X_sub_C _⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y e
    have q := congrArg (fun r : {Q : monicFactorsMod θ p // Q.1.natDegree=1} => r.1.1.coeff 0) e
    apply Subtype.ext
    simpa [F] using q
  · intro q
    obtain ⟨⟨Q,hQ⟩,hdeg⟩ := q
    obtain ⟨_,monic,dvd⟩ := (Polynomial.mem_normalizedFactors_iff hn).1 (Multiset.mem_toFinset.1 hQ)
    have eq : X-C (-Q.coeff 0)=Q := by
      rw [map_neg,sub_neg_eq_add]; exact (monic.eq_X_add_C hdeg).symm
    have root : (red θ p).IsRoot (-Q.coeff 0) := dvd_iff_isRoot.1 (by rw [eq]; exact dvd)
    refine ⟨⟨-Q.coeff 0,root⟩,?_⟩
    apply Subtype.ext
    exact Subtype.ext eq

noncomputable def degree_one_primes (θ : 𝓞 K) (hp : ¬p∣exponent θ) :
    {I : Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K) // I.1.inertiaDeg ℤ=1} ≃
    {t : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot t} := by
  let E := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  apply Equiv.trans (e₂:=(root_factors θ).symm)
  apply E.subtypeEquiv
  intro I
  have e := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp (E I).2
  change ((E.symm (E I)).1).inertiaDeg ℤ=(E I).1.natDegree at e
  simp only [Equiv.symm_apply_apply] at e
  exact e ▸ Iff.rfl

#print axioms degree_one_primes
end ThreeCubesResearch.HBMTranslatedDegreeOne
