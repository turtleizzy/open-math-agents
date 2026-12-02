import HBMTranslatedLatticeIndex
import HBMTranslatedLowClassEnergy

/-! A cube in any fixed ideal class has the right local density for
divisibility by an arbitrary integral ideal of norm at most its side. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealBoxFibers
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples
  HBMTranslatedLowClassEnergy
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def lattice (I J : NZ K) : AddSubgroup J.val :=
  (I.val*J.val).toAddSubgroup.addSubgroupOf J.val.toAddSubgroup

theorem index (I J : NZ K) : (lattice I J).index=norm K I := by
  have inc : (I.val*J.val).toAddSubgroup≤J.val.toAddSubgroup := Ideal.mul_le_right
  have step := AddSubgroup.relIndex_mul_index inc
  change (lattice I J).index*norm K J=norm K (I*J) at step
  rw [HBMTranslatedIdealRefinement.norm_mul] at step
  exact Nat.eq_of_mul_eq_mul_right (positive J) step

theorem member (I J : NZ K) (v : idealSet K J) :
    ∀ (_ : I.val∣(represented K J v).val),generator K J v∈lattice I J := by
  intro div
  have eq := represented_generator K J v
  change (generator K J v).val∈I.val*J.val
  apply (Ideal.span_singleton_le_iff_mem _).1
  rw [←eq,mul_comm I.val J.val,←Ideal.dvd_iff_le]
  exact mul_dvd_mul_left J.val div

theorem count {S : ℕ} (I J : NZ K) (e : J.val≃ₗ[ℤ]Vec) (z : Vec) (U : Finset (idealSet K J))
    (box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S) :
    (U.filter (fun t => I.val∣(represented K J t).val)).card≤(S/norm K I+1)^3*(norm K I)^2 := by
  classical
  let m := norm K I
  let : NeZero m := ⟨(positive I).ne'⟩
  let H := lattice I J
  have nc : Nat.card (J.val ⧸ H)=m := index I J
  let : Finite (J.val ⧸ H) := Nat.finite_of_card_ne_zero (nc.trans_ne (positive I).ne')
  let : Fintype (J.val ⧸ H) := Fintype.ofFinite _
  let f := (QuotientAddGroup.mk' H).comp e.symm.toAddMonoidHom
  have fs : Function.Surjective f := (QuotientAddGroup.mk'_surjective H).comp e.symm.surjective
  let V := U.filter fun t => I.val∣(represented K J t).val
  let W := V.image (coordinates e)
  have sz : W.card=V.card := card_image_of_injOn (e.injective.comp (generator_injective K J)).injOn
  change V.card≤_
  rw [← sz]
  apply HBMTranslatedLatticeIndex.zero_box (m:=m) f (by simpa [Nat.card_eq_fintype_card] using nc) fs z W
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.1 hw
    exact box t (mem_filter.1 ht).1
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.1 hw
    change (QuotientAddGroup.mk' H) (e.symm (e (generator K J t)))=0
    rw [e.symm_apply_apply]
    exact (QuotientAddGroup.eq_zero_iff _).2 (member I J t (mem_filter.1 ht).2)

theorem density {S : ℕ} (I J : NZ K) (short : norm K I≤S) (e : J.val≃ₗ[ℤ]Vec)
    (z : Vec) (U : Finset (idealSet K J))
    (box : ∀ t∈U,∀ i,z i≤coordinates e t i ∧ coordinates e t i<z i+S) :
    ((U.filter (fun t => I.val∣(represented K J t).val)).card:ℝ)≤8*(S:ℝ)^3/norm K I := by
  have m := positive I
  have p : (0:ℝ)<norm K I := by exact_mod_cast m
  have bound := count I J e z U box
  have q : ((S/norm K I:ℕ):ℝ)≤(S:ℝ)/norm K I := by
    apply (le_div_iff₀ p).2;exact_mod_cast Nat.div_mul_le_self _ _
  have lo : 1≤(S:ℝ)/norm K I := (one_le_div p).2 (by exact_mod_cast short)
  calc
    _ ≤ (((S/norm K I:ℕ):ℝ)+1)^3*(norm K I:ℝ)^2 := by exact_mod_cast bound
    _ ≤ ((S:ℝ)/norm K I+(S:ℝ)/norm K I)^3*(norm K I:ℝ)^2 := by gcongr
    _ = _ := by field_simp;ring

#print axioms index
#print axioms density
end ThreeCubesResearch.HBMTranslatedIdealBoxFibers
