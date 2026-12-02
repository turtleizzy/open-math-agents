import HBMTranslatedHeckeMinkowskiChart
import HBMTranslatedHeckePeriodicAngularVolume

/-! Every nonzero unit frequency reaches every real angular argument
on a positive ray of the full real Minkowski chart. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeArchReach
open NumberField NumberField.Units NumberField.InfinitePlace NumberField.mixedEmbedding Finset Complex
  HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart
  HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeMinkowskiChart
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeLogOscillation HBMTranslatedHeckeRiemannCells
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem pairing (t : Fin (rank K)→ℝ) (x : Kˣ) :
    ∑ w : InfinitePlace K,frequencies K t w*Real.log (w (x:K))=(2*Real.pi)*(∑ i,t i*coord K x i) := by
  symm
  simp_rw [HBMTranslatedHeckeArchCoordinates.expand,Finset.mul_sum,frequencies,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro w _;apply sum_congr rfl;intro i _;ring

theorem nonzero (t : Fin (rank K)→ℝ) (ne : t≠0) : ∃ w,frequencies K t w≠0 := by
  by_contra! no
  apply ne;funext i
  have h:=pairing t (unitMap K (fundSystem K i))
  simp only [no,zero_mul,sum_const_zero,coord_fund,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  change t i=0
  simpa only [sum_ite_eq,mem_univ,if_true] using (mul_eq_zero.1 h.symm).resolve_left (by positivity)

theorem positive_forms (e : J.val≃ₗ[ℤ]Vec) (v : InfinitePlace K→ℝ) :
    ∃ u : Space,∀ w,form e w u=(Real.exp (v w):ℂ) := by
  let P : mixedSpace K := (fun w => Real.exp (v w.val),fun w => (Real.exp (v w.val):ℂ))
  let u := (extension J e).symm P
  have val : extension J e u=P := (extension J e).apply_symm_apply P
  refine ⟨u,?_⟩;intro w
  rcases isReal_or_isComplex w with real|comp
  · exact (real_value J e u w real).symm.trans (congrArg (fun z : mixedSpace K => (z.1 ⟨w,real⟩:ℂ)) val)
  · exact (complex_value J e u w comp).symm.trans (congrArg (fun z : mixedSpace K => z.2 ⟨w,comp⟩) val)

theorem reach (e : J.val≃ₗ[ℤ]Vec) (t : Fin (rank K)→ℝ) (ne : t≠0) (a : ℝ) :
    ∃ u : Space,(∀ w,form e w u≠0) ∧ angle (form e) (frequencies K t) u=a := by
  obtain ⟨w,nw⟩:=nonzero t ne
  let v : InfinitePlace K→ℝ:=Pi.single w (a/frequencies K t w)
  obtain ⟨u,val⟩:=positive_forms e v
  refine ⟨u,fun i => by rw [val];exact ofReal_ne_zero.2 (Real.exp_pos _).ne',?_⟩
  unfold angle;simp_rw [val,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp]
  dsimp only [v];rw [Finset.sum_eq_single w]
  · simp only [Pi.single_eq_same];field_simp
  · intro j _ no;simp [Pi.single_eq_of_ne no]
  · simp

#print axioms reach
end ThreeCubesResearch.HBMTranslatedHeckeArchReach
