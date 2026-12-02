import HBMTranslatedHeckeClassFilter
import HBMTranslatedHeckePhase

/-! Every complete residue grid of an integral ideal lattice has
exact cancellation against any nonprincipal finite character in (7.1). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeResidueGrid
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeRough HBMTranslatedHeckeClassFilter HBMTranslatedPrimitiveTriples
  HBMTranslatedSmallCRT HBMTranslatedHeckeCharacters Finset
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def lift (q : ℕ) (r : Fin 3→ZMod q) : Vec := fun i => (r i).val

theorem residue_lift (q : ℕ) [NeZero q] (r : Fin 3→ZMod q) : residue q (lift q r)=r := by
  funext i;simp [residue,lift]

variable (q : ℕ) [NeZero q] (e : J.val≃ₗ[ℤ]Vec) (α : idealSet K J)
  (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)

def grid : (Fin 3→ZMod q)→(𝓞 K)⧸Ideal.span {(q:𝓞 K)} :=
  fun r => scalar (Ideal.span {(q:𝓞 K)}) α cop (e.symm (lift q r))

theorem evaluate (x : J.val) : grid q e α cop (residue q (e x))=scalar _ α cop x := by
  apply (scalar_equal _ α cop _ _).2
  apply (coordinate_class q e _ _).1
  rw [e.apply_symm_apply,residue_lift]

theorem bijection : Function.Bijective (grid q e α cop) := by
  constructor
  · intro u v eq
    have w := (coordinate_class q e _ _).2 ((scalar_equal _ α cop _ _).1 eq)
    simpa only [LinearEquiv.apply_symm_apply,residue_lift] using w
  · intro w
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective w
    let x : J.val := ⟨a*(generator K J α).val,J.val.mul_mem_left _ (generator K J α).property⟩
    refine ⟨residue q (e x),?_⟩
    rw [evaluate]
    symm;apply (quotient_unique _ α cop x).choose_spec.2
    exact ⟨a,rfl,by simp [x]⟩

theorem zero_sum (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nontrivial : χ≠1) :
    ∑ r : Fin 3→ZMod q,χ (grid q e α cop r)=0 := by
  let _ := Fintype.ofEquiv (Fin 3→ZMod q) (Equiv.ofBijective _ (bijection q e α cop))
  rw [(bijection q e α cop).sum_comp χ]
  exact MulChar.sum_eq_zero_of_ne_one nontrivial

theorem unit_bound (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (r : Fin 3→ZMod q) :
    ‖χ (grid q e α cop r)‖≤1 := by
  let _ := Fintype.ofEquiv (Fin 3→ZMod q) (Equiv.ofBijective _ (bijection q e α cop))
  by_cases h : IsUnit (grid q e α cop r)
  · obtain ⟨u,hu⟩ := h
    rw [←hu]
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)).le
  · simp [MulChar.map_nonunit χ h]

#print axioms bijection
#print axioms zero_sum
end ThreeCubesResearch.HBMTranslatedHeckeResidueGrid
