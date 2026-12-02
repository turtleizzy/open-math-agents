import HBMTranslatedHeckeClass

/-! The entire noncoprime residue class contributes zero to the rough
prime-product weight d_n in HBM 2002 (5.1), before Proposition 7.1.
The reduction is made in the fixed ideal lattice, without any assumption
on the class ideal at the primes of the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRough
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedLowClassEnergy
  HBMTranslatedSmallCRT HBMTranslatedHeckeClass
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem gcd_equal (Q : Ideal (𝓞 K)) (α β : idealSet K J)
    (h : (generator K J β).val-(generator K J α).val∈J.val*Q) :
    (represented K J β).val⊔Q=(represented K J α).val⊔Q := by
  apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J)
  rw [Ideal.mul_sup,Ideal.mul_sup,represented_generator,represented_generator]
  exact residue_span _ h

theorem coordinate_class (q : ℕ) (e : J.val≃ₗ[ℤ]HBMTranslatedPrimitiveTriples.Vec) (x y : J.val) :
    residue q (e x)=residue q (e y) ↔ x.val-y.val∈J.val*Ideal.span {(q:𝓞 K)} := by
  rw [mul_comm J.val,Ideal.mem_span_singleton_mul]
  constructor
  · intro h
    have dvd (i) : (q:ℤ)∣e x i-e y i := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h i).symm
    choose a ha using dvd
    refine ⟨(e.symm a).val,(e.symm a).property,?_⟩
    have eq : (q:ℤ) • e.symm a=x-y := e.injective (by
      rw [map_smul,map_sub,e.apply_symm_apply];funext i;exact (ha i).symm)
    have he : (q:ℤ) • (e.symm a).val=x.val-y.val := congrArg Subtype.val eq
    simpa only [zsmul_eq_mul,Int.cast_natCast] using he
  · rintro ⟨a,ha,h⟩
    let z : J.val := ⟨a,ha⟩
    have eq : (q:ℤ) • z=x-y := Subtype.ext (show (q:ℤ) • a=x.val-y.val by simpa only [zsmul_eq_mul,Int.cast_natCast] using h)
    have ce := congrArg (fun t : J.val => e t) eq
    rw [map_smul,map_sub] at ce
    funext i
    symm
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2
    exact ⟨e z i,(congrFun ce i).symm⟩

/-- A finite product of ideals maximal among proper ideals, each with
norm strictly greater than the modulus norm, is coprime to the modulus.
This includes repeated factors and the empty product. -/
theorem coprime_product {I Q : NZ K} (r : ℕ) (p : Fin r→Ideal (𝓞 K))
    (fac : I.val=∏ i,p i) (prime : ∀ i,(p i).IsMaximal)
    (low : ∀ i,norm K Q<(p i).absNorm) : I.val⊔Q.val=⊤ := by
  by_contra h
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal _ h
  have qle : Q.val≤M := le_sup_right.trans le
  have nz : M≠⊥ := by intro z;rw [z,le_bot_iff] at qle;exact (nonZeroDivisors.coe_ne_zero Q) qle
  have pm := Ideal.prime_of_isPrime nz hM.isPrime
  have d := Ideal.dvd_iff_le.2 (le_sup_left.trans le)
  rw [fac] at d
  obtain ⟨i,_,hi⟩ := pm.exists_mem_finset_dvd d
  have eq : p i=M := (prime i).eq_of_le hM.ne_top (Ideal.dvd_iff_le.1 hi)
  have nd := map_dvd Ideal.absNorm (Ideal.dvd_iff_le.2 qle)
  have hi' := Nat.le_of_dvd (positive Q) nd
  exact (not_le_of_gt (low i)) (eq ▸ hi')

/-- Vanishing uses the actual product support, so it applies to arbitrary
complex prime-factor weights as well as the logarithmic weights in (5.1). -/
theorem noncoprime (Q : NZ K) (α : idealSet K J) (bad : (represented K J α).val⊔Q.val≠⊤)
    (U : Finset (idealSet K J)) (a : idealSet K J→ℂ)
    (support : ∀ β∈U,a β≠0 → ∃ r : ℕ,∃ p : Fin r→Ideal (𝓞 K),
       (represented K J β).val=∏ i,p i ∧ (∀ i,(p i).IsMaximal) ∧ ∀ i,norm K Q<(p i).absNorm) :
    (∑ β∈U.filter (fun β => (generator K J β).val-(generator K J α).val∈J.val*Q.val),a β)=0 := by
  apply sum_eq_zero;intro β hβ;by_contra ne
  obtain ⟨u,con⟩ := mem_filter.1 hβ
  obtain ⟨r,p,f,pm,lb⟩ := support β u ne
  exact bad ((gcd_equal Q.val α β con).symm.trans (coprime_product r p f pm lb))

#print axioms coordinate_class
#print axioms coprime_product
#print axioms noncoprime
end ThreeCubesResearch.HBMTranslatedHeckeRough
