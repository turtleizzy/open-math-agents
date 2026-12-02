import HBMTranslatedIdealBoxFibers
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The finite residue space in HBM 2002 (7.1). A generator of a
represented ideal coprime to the modulus identifies all coordinate
classes of the fixed ideal lattice with the quotient ring. The fixed
class ideal is allowed to have common primes with the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClass
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem cancel_le {I B : Ideal (𝓞 K)} (h : J.val*I≤J.val*B) : I≤B :=
  Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left (nonZeroDivisors.coe_ne_zero J)).1 (Ideal.dvd_iff_le.2 h))

theorem residue_span {R : Type*} [CommRing R] (I : Ideal R) {a b : R} (ab : a-b∈I) :
    Ideal.span {a}⊔I=Ideal.span {b}⊔I := by
  have inc (x y : R) (h : x-y∈I) : Ideal.span {x}⊔I≤Ideal.span {y}⊔I := by
    apply sup_le _ le_sup_right
    apply (Ideal.span_singleton_le_iff_mem _).2
    have p : x-y∈Ideal.span {y}⊔I := (show I≤_ from le_sup_right) h
    have q : y∈Ideal.span {y}⊔I := (show Ideal.span {y}≤_ from le_sup_left) (Ideal.subset_span (Set.mem_singleton _))
    simpa using (Ideal.span {y}⊔I).add_mem p q
  exact le_antisymm (inc _ _ ab) (inc _ _ (by simpa only [neg_sub] using I.neg_mem ab))

theorem generator_covers (Q : Ideal (𝓞 K)) (α : idealSet K J)
    (cop : (represented K J α).val⊔Q=⊤) :
    Ideal.span {(generator K J α).val}⊔J.val*Q=J.val := by
  rw [←represented_generator,←Ideal.mul_sup,cop,←Ideal.one_eq_top,mul_one]

theorem scalar_exists (Q : Ideal (𝓞 K)) (α : idealSet K J)
    (cop : (represented K J α).val⊔Q=⊤) (x : J.val) :
    ∃ a : 𝓞 K,x.val-a*(generator K J α).val∈J.val*Q := by
  have mem := (generator_covers Q α cop).ge x.property
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.1 mem
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.1 hu
  refine ⟨a,?_⟩
  rwa [←eq,ha,show a*(generator K J α).val=(generator K J α).val*a by ring,add_sub_cancel_left]

theorem scalar_zero (Q : Ideal (𝓞 K)) (α : idealSet K J)
    (cop : (represented K J α).val⊔Q=⊤) (a : 𝓞 K) :
    a*(generator K J α).val∈J.val*Q ↔ a∈Q := by
  constructor
  · intro h
    have small : Ideal.span {a}*(represented K J α).val≤Q := by
      apply cancel_le (J:=J)
      rw [mul_left_comm,represented_generator,Ideal.span_singleton_mul_span_singleton]
      exact (Ideal.span_singleton_le_iff_mem _).2 h
    apply (Ideal.span_singleton_le_iff_mem _).1
    calc
      Ideal.span {a}=Ideal.span {a}*((represented K J α).val⊔Q) := by rw [cop,←Ideal.one_eq_top,mul_one]
      _ ≤ Q := by rw [Ideal.mul_sup];exact sup_le small Ideal.mul_le_right
  · intro h
    rw [mul_comm a];exact Ideal.mul_mem_mul (generator K J α).property h

theorem quotient_unique (Q : Ideal (𝓞 K)) (α : idealSet K J)
    (cop : (represented K J α).val⊔Q=⊤) (x : J.val) :
    ∃! r : (𝓞 K)⧸Q,∃ a : 𝓞 K,Ideal.Quotient.mk Q a=r ∧ x.val-a*(generator K J α).val∈J.val*Q := by
  obtain ⟨a,ha⟩ := scalar_exists Q α cop x
  refine ⟨Ideal.Quotient.mk Q a,⟨a,rfl,ha⟩,?_⟩
  rintro z ⟨b,rfl,hb⟩
  apply Ideal.Quotient.eq.2
  apply (scalar_zero Q α cop _).1
  have h := (J.val*Q).sub_mem ha hb
  convert h using 1 <;> ring

def scalar (Q : Ideal (𝓞 K)) (α : idealSet K J) (cop : (represented K J α).val⊔Q=⊤)
    (x : J.val) : (𝓞 K)⧸Q := (quotient_unique Q α cop x).choose

theorem scalar_spec (Q : Ideal (𝓞 K)) (α : idealSet K J) (cop : (represented K J α).val⊔Q=⊤)
    (x : J.val) : ∃ a : 𝓞 K,Ideal.Quotient.mk Q a=scalar Q α cop x ∧ x.val-a*(generator K J α).val∈J.val*Q :=
  (quotient_unique Q α cop x).choose_spec.1

theorem scalar_equal (Q : Ideal (𝓞 K)) (α : idealSet K J) (cop : (represented K J α).val⊔Q=⊤)
    (x y : J.val) : scalar Q α cop x=scalar Q α cop y ↔ x.val-y.val∈J.val*Q := by
  obtain ⟨a,ax,hx⟩ := scalar_spec Q α cop x
  obtain ⟨b,by',hy⟩ := scalar_spec Q α cop y
  rw [←ax,←by',Ideal.Quotient.eq,←scalar_zero Q α cop]
  have gap := (J.val*Q).sub_mem hx hy
  constructor
  · intro h
    convert (J.val*Q).add_mem gap h using 1 <;> ring
  · intro h
    convert (J.val*Q).sub_mem h gap using 1 <;> ring

/-- The gcd ideal is also preserved in an arbitrary ideal class. -/
theorem gcd_ideal (Q : Ideal (𝓞 K)) (α β : idealSet K J) (cop : (represented K J α).val⊔Q=⊤)
    (a : 𝓞 K) (res : (generator K J β).val-a*(generator K J α).val∈J.val*Q) :
    (represented K J β).val⊔Q=Ideal.span {a}⊔Q := by
  have e : (represented K J β).val⊔Q=Ideal.span {a}*(represented K J α).val⊔Q := by
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J)
    rw [Ideal.mul_sup,Ideal.mul_sup,represented_generator,mul_left_comm J.val (Ideal.span {a}),
      represented_generator,Ideal.span_singleton_mul_span_singleton]
    exact residue_span _ res
  rw [e,Ideal.mul_sup_eq_of_coprime_right cop]

#print axioms quotient_unique
#print axioms scalar_equal
#print axioms gcd_ideal
end ThreeCubesResearch.HBMTranslatedHeckeClass
