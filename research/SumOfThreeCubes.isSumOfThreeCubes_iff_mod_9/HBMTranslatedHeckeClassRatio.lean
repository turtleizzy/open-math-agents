import HBMTranslatedHeckeResidueLift

/-! The ratio of two fixed-class generators agrees with the genuine
ideal quotient and has a coprime rational presentation even when their
common-class ideal is noncoprime to the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassRatio
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives HBMTranslatedHeckeClass
  HBMTranslatedHeckeResidueLift FractionalIdeal
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem nonzero (α : idealSet K J) : (generator K J α).val≠0 := by
  intro h
  have e := represented_generator K J α
  rw [h,Ideal.span_singleton_zero] at e
  exact (mul_ne_zero (nonZeroDivisors.coe_ne_zero J) (nonZeroDivisors.coe_ne_zero (represented K J α))) e

def genField (α : idealSet K J) : Kˣ :=
  _root_.Units.mk0 ((generator K J α).val:K) (by exact_mod_cast nonzero α)

theorem principal (α : idealSet K J) : FractionalIdeal.mk0 K J*FractionalIdeal.mk0 K (represented K J α)=
    toPrincipalIdeal (𝓞 K) K (genField α) := by
  apply _root_.Units.ext
  simp only [_root_.Units.val_mul,FractionalIdeal.coe_mk0,coe_toPrincipalIdeal,←coeIdeal_mul,
    represented_generator,coeIdeal_span_singleton];rfl

theorem quotient (α β : idealSet K J) : FractionalIdeal.mk0 K (represented K J β)/
    FractionalIdeal.mk0 K (represented K J α)=toPrincipalIdeal (𝓞 K) K (genField β/genField α) := by
  rw [map_div,←principal,←principal,mul_div_mul_left_eq_div]

theorem choose_den {R : Type*} [CommRing R] (I Q : Ideal R) (h : I⊔Q=⊤) :
    ∃ d∈I,Ideal.Quotient.mk Q d=1 := by
  have mem : (1:R)∈I⊔Q := by rw [h];trivial
  obtain ⟨d,hd,b,hb,eq⟩ := Submodule.mem_sup.1 mem
  refine ⟨d,hd,?_⟩
  have e := congrArg (Ideal.Quotient.mk Q) eq
  rwa [map_add,(Ideal.Quotient.eq_zero_iff_mem).2 hb,add_zero,map_one] at e

theorem unit_of_span {R : Type*} [CommRing R] (Q : Ideal R) (a : R) (cop : Ideal.span {a}⊔Q=⊤) :
    IsUnit (Ideal.Quotient.mk Q a) := by
  obtain ⟨d,hd,eq⟩ := choose_den _ _ cop
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.1 hd
  apply isUnit_iff_exists_inv.2;exact ⟨Ideal.Quotient.mk Q b,by rwa [←map_mul,←hb]⟩

theorem regular_ratio (Q : Ideal (𝓞 K)) (proper : Q≠⊤) (α β : idealSet K J)
    (ca : (represented K J α).val⊔Q=⊤) (cb : (represented K J β).val⊔Q=⊤) :
    ∃ a b : regular Q,liftField Q a/liftField Q b=genField β/genField α ∧
      (((liftResidue Q a/liftResidue Q b):((𝓞 K)⧸Q)ˣ):((𝓞 K)⧸Q))=scalar Q α ca (generator K J β) := by
  let : Nontrivial ((𝓞 K)⧸Q) := Ideal.Quotient.nontrivial_iff.2 proper
  let I := (represented K J α).val
  let x := (generator K J α).val
  let y := (generator K J β).val
  obtain ⟨d,hd,dq⟩ := choose_den I Q ca
  have dn : d≠0 := by intro z;rw [z,map_zero] at dq;exact zero_ne_one dq
  have mulmem : y*d∈Ideal.span {x} := represented_generator K J α ▸ Ideal.mul_mem_mul (generator K J β).property hd
  obtain ⟨a,a_eq⟩ := Ideal.mem_span_singleton.1 mulmem
  obtain ⟨v,hv,gv⟩ := scalar_spec Q α ca (generator K J β)
  have u : IsUnit (Ideal.Quotient.mk Q v) := unit_of_span Q v ((gcd_ideal Q α β ca v gv).symm.trans cb)
  have mem : d*(y-v*x)∈Ideal.span {x}*Q := by
    rw [←represented_generator]
    convert Ideal.mul_mem_mul hd gv using 1 <;> dsimp only [I] <;> ac_rfl
  obtain ⟨k,hk,ke⟩ := Ideal.mem_span_singleton_mul.1 mem
  have av : a-d*v=k := by
    apply mul_left_cancel₀ (nonzero α)
    change x*(a-d*v)=x*k
    rw [ke,mul_sub,←a_eq];ring
  have aq : Ideal.Quotient.mk Q a=Ideal.Quotient.mk Q v := by
    have eq := Ideal.Quotient.eq.2 (show a-d*v∈Q from av ▸ hk)
    rwa [map_mul,dq,one_mul] at eq
  have an : a≠0 := by intro z;rw [z,map_zero] at aq;exact u.ne_zero aq.symm
  let A : regular Q := ⟨a,an,aq.symm ▸ u⟩
  let B : regular Q := ⟨d,dn,dq.symm ▸ isUnit_one⟩
  refine ⟨A,B,?_ ,?_⟩
  · apply (div_eq_div_iff_mul_eq_mul).2
    apply _root_.Units.ext
    change (a:K)*(x:K)=(y:K)*(d:K)
    exact_mod_cast (mul_comm a x).trans a_eq.symm
  · have b1 : liftResidue Q B=1 := _root_.Units.ext (by simpa [liftResidue,B] using dq)
    rw [b1,_root_.div_one]
    simpa [liftResidue,A] using aq.trans hv

#print axioms quotient
#print axioms regular_ratio
end ThreeCubesResearch.HBMTranslatedHeckeClassRatio
