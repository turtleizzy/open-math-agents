import HBMTranslatedIdealMoment

/-! An integral ideal class is represented by generators of JI in the
fundamental cone, where J is a fixed ideal in the inverse class. The only
multiplicity is the torsion order. This treats nonprincipal classes. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedClassRepresentatives
open Finset NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone HBMTranslatedIdealCounting
open scoped nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K] (J : NZ K)

abbrev ClassIdeals := {I : NZ K // ClassGroup.mk0 I=(ClassGroup.mk0 J)⁻¹}

private def X (a : idealSet K J) := (idealSetEquiv K J a).val
private def P (a : idealSet K J) : NZ K := (integerSetEquiv K (X K J a)).1.val
private def T (a : idealSet K J) := (integerSetEquiv K (X K J a)).2

private theorem principal_dvd (a : idealSet K J) : J∣P K J a := by
  apply nonZeroDivisors_dvd_iff_dvd_coe.2
  rw [Ideal.dvd_iff_le]
  change (integerSetEquiv K (X K J a)).1.val.val≤J.val
  rw [integerSetEquiv_apply_fst,Ideal.span_singleton_le_iff_mem]
  exact (idealSetEquiv K J a).property

def represented (a : idealSet K J) : NZ K :=
  (Equiv.dvd J).symm ⟨P K J a,principal_dvd K J a⟩

private theorem principal_eq (a : idealSet K J) : J*represented K J a=P K J a := by
  exact congrArg Subtype.val ((Equiv.dvd J).apply_symm_apply ⟨_,principal_dvd K J a⟩)

/-- The actual algebraic integer in J which generates JI. -/
def generator (a : idealSet K J) : J.val :=
  ⟨preimageOfMemIntegerSet (X K J a),(idealSetEquiv K J a).property⟩

theorem represented_generator (a : idealSet K J) :
    J.val*(represented K J a).val=Ideal.span {(generator K J a).val} := by
  exact (congrArg Subtype.val (principal_eq K J a)).trans (integerSetEquiv_apply_fst (X K J a))

theorem generator_injective : Function.Injective (generator K J) := by
  intro a b e
  apply (idealSetEquiv K J).injective
  apply Subtype.ext
  apply Subtype.ext
  have p := congrArg (fun u : J.val => mixedEmbedding K ((u.val:𝓞 K):K)) e
  simpa only [generator,mixedEmbedding_preimageOfMemIntegerSet,X] using p

theorem represented_class (a : idealSet K J) : ClassGroup.mk0 (represented K J a)=(ClassGroup.mk0 J)⁻¹ := by
  have pr : ClassGroup.mk0 (P K J a)=1 := (ClassGroup.mk0_eq_one_iff _).2 (integerSetEquiv K (X K J a)).1.property
  rw [←principal_eq,_root_.map_mul] at pr
  exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

private theorem inject : Function.Injective (fun a => (represented K J a,T K J a)) := by
  intro a b e
  have r := congrArg (fun z : NZ K×torsion K => z.1) e
  have t := congrArg (fun z : NZ K×torsion K => z.2) e
  have p : P K J a=P K J b := (principal_eq K J a).symm.trans
    ((congrArg (fun z => J*z) r).trans (principal_eq K J b))
  apply (idealSetEquiv K J).injective
  apply Subtype.ext
  apply (integerSetEquiv K).injective
  exact Prod.ext (Subtype.ext p) t

private theorem surject (I : ClassIdeals K J) (t : torsion K) :
    ∃ a : idealSet K J, represented K J a=I.val ∧ T K J a=t := by
  let P0 := J*I.val
  have cp : ClassGroup.mk0 P0=1 := by
    dsimp only [P0]; rw [_root_.map_mul,I.property,mul_inv_cancel]
  let p : {u : NZ K // Submodule.IsPrincipal u.val} := ⟨P0,(ClassGroup.mk0_eq_one_iff _).1 cp⟩
  let x := (integerSetEquiv K).symm (p,t)
  have ex : integerSetEquiv K x=(p,t) := (integerSetEquiv K).apply_symm_apply _
  have pe := congrArg (fun z : {u : NZ K // Submodule.IsPrincipal u.val}×torsion K => z.1.val.val) ex
  rw [integerSetEquiv_apply_fst] at pe
  have mj : (preimageOfMemIntegerSet x : 𝓞 K)∈J.val := by
    apply (Ideal.span_singleton_le_iff_mem J.val).1
    rw [pe]
    exact Ideal.dvd_iff_le.1 (dvd_mul_right J.val I.val.val)
  let a := (idealSetEquiv K J).symm ⟨x,mj⟩
  have xa : X K J a=x := congrArg Subtype.val ((idealSetEquiv K J).apply_symm_apply ⟨x,mj⟩)
  have e2 : integerSetEquiv K (X K J a)=(p,t) := xa ▸ ex
  refine ⟨a,?_,congrArg Prod.snd e2⟩
  have e3 : P K J a=P0 := congrArg (fun z : {u : NZ K // Submodule.IsPrincipal u.val}×torsion K => z.1.val) e2
  exact mul_left_cancel ((principal_eq K J a).trans e3)

def classEquiv : idealSet K J ≃ ClassIdeals K J × torsion K := by
  let f (a) : ClassIdeals K J × torsion K := (⟨represented K J a,represented_class K J a⟩,T K J a)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    exact inject K J (congrArg (fun z : ClassIdeals K J×torsion K => (z.1.val,z.2)) e)
  · rintro ⟨I,t⟩
    obtain ⟨a,ha,ht⟩ := surject K J I t
    exact ⟨a,Prod.ext (Subtype.ext ha) ht⟩

theorem fiber_bound (W : Finset (idealSet K J)) (I : NZ K) :
    (W.filter fun a => represented K J a=I).card≤torsionOrder K := by
  classical
  let : Fintype (torsion K) := Fintype.ofFinite _
  let sub := W.filter fun a => represented K J a=I
  have inj : Set.InjOn (T K J) (sub:Set _) := fun _ hx _ hy e =>
    inject K J (Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e)
  simpa [torsionOrder,Nat.card_eq_fintype_card] using
    card_le_card_of_injOn (t:=(univ:Finset (torsion K))) (T K J) (fun _ _ => mem_univ _) inj

#print axioms classEquiv
#print axioms fiber_bound
end ThreeCubesResearch.HBMTranslatedClassRepresentatives
