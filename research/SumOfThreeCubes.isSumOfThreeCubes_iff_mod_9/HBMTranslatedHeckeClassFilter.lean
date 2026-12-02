import HBMTranslatedHeckeCharacters
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Two projections in Heath-Brown–Moroz §7. The rational modulus (q)
has norm q³ in every cubic field; rough prime products contribute zero
in noncoprime coordinate classes. For ideals of a fixed class, the second
character projection (7.2) is exact for all weights. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassFilter
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedSmallCRT
  HBMTranslatedHeckeClass HBMTranslatedHeckeRough HBMTranslatedHeckeCharacters
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def rationalMod (K : Type*) [Field K] [NumberField K] {q : ℕ} (qp : 0<q) : NZ K :=
  ⟨Ideal.span {(q:𝓞 K)},mem_nonZeroDivisors_iff_ne_zero.2 (by
    change Ideal.span {(q:𝓞 K)}≠⊥;rw [ne_eq,Ideal.span_singleton_eq_bot];exact_mod_cast qp.ne')⟩

theorem rational_norm (deg : Module.finrank ℚ K=3) {q : ℕ} (qp : 0<q) :
    norm K (rationalMod K qp)=q^3 := by
  change Ideal.absNorm (Ideal.span {(q:𝓞 K)})=q^3
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,deg]

theorem bad_class (deg : Module.finrank ℚ K=3) {q L : ℕ} (qp : 0<q) (small : q^3<L)
    (e : J.val≃ₗ[ℤ]HBMTranslatedPrimitiveTriples.Vec)
    (α : idealSet K J) (bad : (represented K J α).val⊔(rationalMod K qp).val≠⊤)
    (U : Finset (idealSet K J)) (a : idealSet K J→ℂ)
    (support : ∀ β∈U,a β≠0 → ∃ r : ℕ,∃ p : Fin r→Ideal (𝓞 K),
       (represented K J β).val=∏ i,p i ∧ (∀ i,(p i).IsMaximal) ∧ ∀ i,L≤(p i).absNorm) :
    (∑ β∈U.filter (fun β => residue q (e (generator K J β))=residue q (e (generator K J α))),a β)=0 := by
  simp_rw [coordinate_class]
  apply noncoprime (rationalMod K qp) α bad
  intro β h ne
  obtain ⟨r,p,eq,prime,low⟩ := support β h ne
  exact ⟨r,p,eq,prime,fun i => (rational_norm deg qp).trans_lt (small.trans_le (low i))⟩

theorem fixed_class (C : ClassGroup (𝓞 K)) (U : Finset (NZ K)) (a : NZ K→ℂ) :
    (Nat.card (ClassGroup (𝓞 K)) : ℂ)*(∑ I∈U.filter (fun I => ClassGroup.mk0 I=C),a I)=
      ∑ᶠ χ : MulChar (ClassGroup (𝓞 K)) ℂ,∑ I∈U,χ ((ClassGroup.mk0 I)*C⁻¹)*a I := by
  let : Fintype (MulChar (ClassGroup (𝓞 K)) ℂ) := Fintype.ofFinite _
  have hcard : Nat.card (ClassGroup (𝓞 K))ˣ=Nat.card (ClassGroup (𝓞 K)) :=
    Nat.card_congr toUnits.symm.toEquiv
  rw [finsum_eq_sum_of_fintype,Finset.sum_comm,Finset.sum_filter,Finset.mul_sum]
  apply sum_congr rfl;intro I _
  rw [←Finset.sum_mul,orthogonal,hcard,mul_inv_eq_one]
  split <;> simp_all

#print axioms rational_norm
#print axioms bad_class
#print axioms fixed_class
end ThreeCubesResearch.HBMTranslatedHeckeClassFilter
