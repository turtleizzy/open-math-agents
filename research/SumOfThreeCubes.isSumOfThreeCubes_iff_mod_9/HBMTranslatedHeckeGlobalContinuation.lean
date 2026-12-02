import HBMTranslatedHeckeClassContinuation

/-! A holomorphic continuation of the actual ideal Euler product for
the lift of every nonprincipal finite residue character modulo (q) in
every cubic number field. All ideal classes, both parities and all
omitted Euler factors are included. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGlobalContinuation
open NumberField NumberField.Units Complex Finset HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeMellinSeries HBMTranslatedHeckeClassContinuation HBMTranslatedPrimitiveTriples
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeWeight HBMTranslatedHeckeAbsolute HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def anchor (c : ClassGroup (𝓞 K)) : NZ K := (ClassGroup.mk0_surjective c⁻¹).choose

theorem anchor_class (c : ClassGroup (𝓞 K)) : (ClassGroup.mk0 (anchor c))⁻¹=c := by
  rw [anchor,(ClassGroup.mk0_surjective c⁻¹).choose_spec,inv_inv]

theorem basis (deg : Module.finrank ℚ K=3) (J : NZ K) : Nonempty (J.val ≃ₗ[ℤ]Vec) := by
  have h := Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) J.val
    (nonZeroDivisors.coe_ne_zero J)
  rw [RingOfIntegers.rank,deg] at h
  change Nonempty (J.val.restrictScalars ℤ ≃ₗ[ℤ](Fin 3→ℤ))
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  simpa using h

def global (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (s : ℂ) :=
  ∑ c : ClassGroup (𝓞 K),continuation (anchor c) (idealValue Q ν) s

theorem euler (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (s : ℂ) (hs : 1<s.re) :
    global Q ν s=productValue (imprimitive Q ν) s := by
  have ab : Summable (weight Q ν s) :=
    ((summable_ideals K hs).of_nonneg_of_le (fun I => norm_nonneg _) (absolute Q ν s)).of_norm
  rw [HBMTranslatedHeckeWeight.genuine _ _ hs]
  have h := (ab.hasSum.tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [tsum_fintype] at h
  rw [←h,global]
  apply sum_congr rfl;intro c _
  rw [agrees deg _ _ (unit _ ν) s hs,series]
  change (∑' I : {I : NZ K // ClassGroup.mk0 I=(ClassGroup.mk0 (anchor c))⁻¹},
    idealValue Q ν I.val*(norm K I.val:ℂ)^(-s))=_
  rw [anchor_class];rfl

theorem continuation_of_nonprincipal (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nc : χ≠1) :
    ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
    (∀ i,0≤t i ∧ t i<1) ∧ HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν ∧
    (∀ s : ℂ,2/3<s.re → DifferentiableAt ℂ (global (modulus (K:=K) q).val ν) s) ∧
    (∀ s : ℂ,1<s.re → global (modulus (K:=K) q).val ν s=productValue (imprimitive (modulus (K:=K) q).val ν) s) := by
  obtain ⟨t,ν,ht,r,cl⟩ := HBMTranslatedHeckeClassContinuation.for_all deg q ql χ nc
  refine ⟨t,ν,ht,r,?_,euler deg _ ν⟩
  intro s hs
  apply DifferentiableAt.fun_sum
  intro c _
  exact (cl (anchor c) (basis deg (anchor c)).some).1 s hs

#print axioms continuation_of_nonprincipal
end ThreeCubesResearch.HBMTranslatedHeckeGlobalContinuation
