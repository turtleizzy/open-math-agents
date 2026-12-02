import HBMTranslatedHeckeRough
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! The character projection (7.1) of Heath-Brown–Moroz (2002) in a
fixed class. It acts on actual integral representatives, also at primes
dividing the auxiliary class ideal. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeCharacters
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedSmallCRT
  HBMTranslatedHeckeClass HBMTranslatedHeckeRough
open scoped nonZeroDivisors Classical

theorem orthogonal (M : Type*) [CommMonoid M] [Finite M] [Fintype (MulChar M ℂ)]
    (a : M) : (∑ χ : MulChar M ℂ,χ a)=if a=1 then (Nat.card Mˣ : ℂ) else 0 := by
  by_cases h : a=1
  · simpa only [h,if_pos,map_one,sum_const,card_univ,nsmul_eq_mul,mul_one,←Nat.card_eq_fintype_card]
      using congrArg (Nat.cast (R:=ℂ)) (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity M ℂ)
  · rw [if_neg h]
    obtain ⟨χ,ne⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity M ℂ h
    refine eq_zero_of_mul_eq_self_left ne ?_
    simp only [Finset.mul_sum,←MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem finite_modulus (Q : NZ K) : Finite ((𝓞 K)⧸Q.val) := by
  apply Nat.finite_of_card_ne_zero
  exact (positive Q).ne'

theorem scalar_one (Q : NZ K) (α : idealSet K J) (cop : (represented K J α).val⊔Q.val=⊤)
    (x : J.val) : scalar Q.val α cop x=1 ↔ x.val-(generator K J α).val∈J.val*Q.val := by
  have ref : scalar Q.val α cop (generator K J α)=1 := by
    symm
    apply (quotient_unique Q.val α cop _).choose_spec.2
    exact ⟨1,map_one _,by simp⟩
  rw [←ref,scalar_equal]

theorem unfiltered (Q : NZ K) (α : idealSet K J) (cop : (represented K J α).val⊔Q.val=⊤)
    (U : Finset (idealSet K J)) (a : idealSet K J→ℂ) :
    (Nat.card ((𝓞 K)⧸Q.val)ˣ : ℂ)*
        (∑ β∈U.filter (fun β => (generator K J β).val-(generator K J α).val∈J.val*Q.val),a β)=
      ∑ᶠ χ : MulChar ((𝓞 K)⧸Q.val) ℂ,∑ β∈U,χ (scalar Q.val α cop (generator K J β))*a β := by
  letI : Finite ((𝓞 K)⧸Q.val) := finite_modulus Q
  letI : Fintype (MulChar ((𝓞 K)⧸Q.val) ℂ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,Finset.sum_comm,Finset.sum_filter,Finset.mul_sum]
  apply sum_congr rfl;intro β _
  rw [←Finset.sum_mul,orthogonal,scalar_one]
  split <;> simp_all

#print axioms orthogonal
#print axioms scalar_one
#print axioms unfiltered
end ThreeCubesResearch.HBMTranslatedHeckeCharacters
