import HBMTranslatedHeckeEmbeddingChart

/-! The real coefficient chart of an arbitrary integral ideal basis is
invertible in Minkowski space. This bounds its coefficient box in terms
of the norms at all archimedean places. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMinkowskiChart
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset Module
  HBMTranslatedPrimitiveTriples HBMTranslatedIdealCounting HBMTranslatedHeckeEmbeddingChart
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

abbrev lattice := idealLattice K (FractionalIdeal.mk0 K J)

def inclusion : J.val →ₗ[ℤ] mixedSpace K :=
  (mixedEmbedding K).toIntAlgHom.toLinearMap.comp
    ((algebraMap (𝓞 K) K).toIntAlgHom.toLinearMap.comp (J.val.subtype.restrictScalars ℤ))

theorem range : LinearMap.range (inclusion J)=lattice J := by
  ext y
  rw [LinearMap.mem_range,mem_idealLattice]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(x.val:K),FractionalIdeal.mem_coeIdeal_of_mem _ x.prop,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx
    exact ⟨⟨a,ha⟩,rfl⟩

def latticeEquiv : J.val ≃ₗ[ℤ] lattice J :=
  (LinearEquiv.ofInjective (inclusion J) (by
    intro a b eq
    apply Subtype.ext
    apply RingOfIntegers.coe_injective (K:=K)
    apply (mixedEmbedding_injective K)
    exact eq)).trans (LinearEquiv.ofEq _ _ (range J))

def basis (e : J.val ≃ₗ[ℤ]Vec) : Basis (Fin 3) ℝ (mixedSpace K) :=
  (((Pi.basisFun ℤ (Fin 3)).map (e.symm.trans (latticeEquiv J))).ofZLatticeBasis ℝ (lattice J))

theorem basis_eq (e : J.val ≃ₗ[ℤ]Vec) (i : Fin 3) :
    basis J e i=mixedEmbedding K (element e (Pi.single i 1)) := by
  rw [basis,Basis.ofZLatticeBasis_apply,Basis.map_apply,Pi.basisFun_apply]
  rfl

def extension (e : J.val ≃ₗ[ℤ]Vec) : (Fin 3→ℝ) ≃L[ℝ] mixedSpace K := (basis J e).equivFunL.symm

theorem expand (e : J.val ≃ₗ[ℤ]Vec) (u : Fin 3→ℝ) :
    extension J e u=∑ i,u i • mixedEmbedding K (element e (Pi.single i 1)) := by
  change (basis J e).equivFun.symm u=_
  simp only [Basis.equivFun_symm_apply,basis_eq]

theorem real_value (e : J.val ≃ₗ[ℤ]Vec) (u : Fin 3→ℝ) (w : InfinitePlace K) (hw : IsReal w) :
    (((extension J e u).1 ⟨w,hw⟩:ℝ):ℂ)=form e w u := by
  rw [expand,form]
  simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply sum_congr rfl;intro i _
  congr 1
  exact embedding_of_isReal_apply hw _

theorem complex_value (e : J.val ≃ₗ[ℤ]Vec) (u : Fin 3→ℝ) (w : InfinitePlace K) (hw : IsComplex w) :
    (extension J e u).2 ⟨w,hw⟩=form e w u := by
  rw [expand,form]
  simp only [Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,Complex.real_smul]
  rfl

theorem reverse_bound (e : J.val ≃ₗ[ℤ]Vec) :
    ∃ C : ℝ,0<C ∧ ∀ (u : Fin 3→ℝ) {B : ℝ},0≤B →
      (∀ w,‖form e w u‖≤B) → ‖u‖≤C*B := by
  let T := extension J e
  refine ⟨‖T.symm.toContinuousLinearMap‖+1,by positivity,?_⟩
  intro u B bp h
  have bd : ‖T u‖≤B := by
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg bp).2
      intro w
      simpa only [←real_value J e u w.val w.prop,Complex.norm_real] using h w.val
    · apply (pi_norm_le_iff_of_nonneg bp).2
      intro w
      simpa only [←complex_value J e u w.val w.prop] using h w.val
  calc
    _ = ‖T.symm (T u)‖ := by rw [T.symm_apply_apply]
    _ ≤ ‖T.symm.toContinuousLinearMap‖*‖T u‖ := T.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul (by linarith) bd (norm_nonneg _) (by positivity)

#print axioms reverse_bound
end ThreeCubesResearch.HBMTranslatedHeckeMinkowskiChart
