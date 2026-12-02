import HBMTranslatedHeckeRadialUnfold
import HBMTranslatedHeckeEvenLift

/-! A power saving for genuine smoothed ideal Hecke sums in every ideal
class of a cubic number field. The finite residue character is even and
nonprincipal. Frequency correction and all omitted Euler factors are exact. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSmoothIdealSaving
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeRadialSaving HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckePhase Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def modulus (q : ℕ) [NeZero q] : NZ K :=
  ⟨Ideal.span {(q:𝓞 K)},mem_nonZeroDivisors_iff_ne_zero.2 (by
    change Ideal.span {(q:𝓞 K)}≠⊥
    rw [Ne,Ideal.span_singleton_eq_bot];exact_mod_cast NeZero.ne q)⟩

theorem proper (q : ℕ) [NeZero q] (large : 1<q) : (modulus (K:=K) q).val≠⊤ := by
  intro eq
  have ns := congrArg Ideal.absNorm eq
  change (Ideal.span {(q:𝓞 K)}).absNorm=(⊤:Ideal (𝓞 K)).absNorm at ns
  rw [Ideal.absNorm_span_natCast,Ideal.absNorm_top] at ns
  have p : 0<Module.finrank ℤ (𝓞 K) := Module.finrank_pos
  exact (Nat.ne_of_gt (Nat.one_lt_pow (by omega : Module.finrank ℤ (𝓞 K)≠0) large)) ns

theorem neg_arch (t : Fin (rank K)→ℝ) (a : Kˣ) : arch K (-t) a=(arch K t a)⁻¹ := by
  apply Multiplicative.toAdd.injective
  change (((∑ i,(-t) i*coord K a i):ℝ):AddCircle (1:ℝ))= -(((∑ i,t i*coord K a i):ℝ):AddCircle (1:ℝ))
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,QuotientAddGroup.mk_neg]

def Realizes (Q : NZ K) (χ : MulChar ((𝓞 K)⧸Q.val) ℂ)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) :=
  ∀ (α : idealSet K J) (ca : (represented K J α).val⊔Q.val=⊤),
    ∃ c : ℂ,‖c‖=1 ∧ ∀ x : Nonzero J,
      χ (scalar Q.val α ca x.val)/HBMTranslatedHeckeEvenLift.value (arch K t (fieldUnit J x))=
        c*idealValue Q.val ν (target J x).val

theorem saving (e : J.val ≃ₗ[ℤ]Vec) (odd : Odd (Module.finrank ℚ K)) :
    ∃ (L δ : ℝ≥0) (D : ℝ),0<δ ∧ 1≤D ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1) (_ : χ (-1)=1),
    ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ i,0≤t i ∧ t i<1) ∧ Realizes (J:=J) (modulus q) χ t ν ∧ ∀ (α : idealSet K J)
      (_ : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤) (Y : ℝ) (_ : (q:ℝ)≤Y),
      ‖∑' I : ClassIdeals K J,weights J Y (idealValue (modulus (K:=K) q).val ν) I‖*torsionOrder K≤
      216*((L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2 := by
  obtain ⟨L,δ,D,dp,hd,bound⟩ := HBMTranslatedHeckeRadialSaving.saving e
  refine ⟨L,δ,D,dp,hd,?_⟩
  intro q inst ql χ nχ even
  let Q := modulus (K:=K) q
  obtain ⟨t,ν,ht,h⟩ := lift (J:=J) Q (proper q ql) odd χ even
  refine ⟨t,ν,ht,h,?_⟩
  intro α cop Y qy
  obtain ⟨c,hc,eval⟩ := h α cop
  let H (x : J.val) := χ (scalar _ α cop x)*coefficient Y x*archValue (-t) (x.val:K)
  have support : Function.support H ⊆ {x : J.val | x.val≠0} := by
    intro x hx
    change x.val≠0
    intro z
    apply hx
    dsimp only [H];rw [coefficient,dif_pos z,mul_zero,zero_mul]
  have un := original J Y (idealValue Q.val ν)
  have eq : (∑' x : J.val,H x)=c*((∑' I : ClassIdeals K J,weights J Y (idealValue Q.val ν) I)*(torsionOrder K:ℂ)) := by
    rw [←tsum_subtype_eq_of_support_subset support,←un,←tsum_mul_left]
    apply tsum_congr
    intro x
    have nz : (x.val.val:K)≠0 := by exact_mod_cast x.property
    have arch_eq : archValue (-t) (x.val.val:K)=(value (arch K t (fieldUnit J x)))⁻¹ := by
      rw [archValue,dif_neg nz]
      change value (arch K (-t) (fieldUnit J x))=_
      rw [neg_arch,value_inv]
    have ev := eval x
    rw [div_eq_mul_inv] at ev
    dsimp only [H]
    rw [arch_eq,coefficient,dif_neg x.property,Complex.ofReal_mul,weights]
    let R : ℂ := HBMTranslatedHeckeRadialNorm.radial (J:=J) Y (target J x).val
    let M : ℂ := mass J x
    let A := (HBMTranslatedHeckeEvenLift.value (arch K t (fieldUnit J x)))⁻¹
    change χ (scalar Q.val α cop x.val)*(R*M)*A=c*(idealValue Q.val ν (target J x).val*R*M)
    calc
      _ = (χ (scalar Q.val α cop x.val)*A)*(R*M) := by ring
      _ = _ := by rw [show χ (scalar Q.val α cop x.val)*A=_ from ev];ring
  have b := bound q Y qy α cop χ nχ (-t)
  change ‖∑' x,H x‖≤_ at b
  simpa only [eq,norm_mul,hc,one_mul,Complex.norm_natCast] using b

#print axioms saving
end ThreeCubesResearch.HBMTranslatedHeckeSmoothIdealSaving
