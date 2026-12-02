import HBMTranslatedHeckeNormForm

/-! A nonzero annular ideal weight supplies a uniform lower bound for
the magnitude of its signed norm polynomial on every normalized lattice.
Thus its positive and negative norm chambers can be separated smoothly. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeNormSeparation
open NumberField NumberField.mixedEmbedding HBMTranslatedPrimitiveTriples HBMTranslatedIdealCounting
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeNormForm
  HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeUnitWindow
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def threshold (K : Type*) [Field K] [NumberField K] (D : ℝ) := (Real.exp (-1)/D)^Module.finrank ℚ K

theorem positive {D : ℝ} (dp : 0<D) : 0<threshold K D := pow_pos (div_pos (Real.exp_pos _) dp) _

theorem separate (e : J.val ≃ₗ[ℤ]Vec) {Y D : ℝ} (yp : 0<Y) (dp : 0<D) (x : Nonzero J)
    (nz : radial (J:=J) Y (target J x).val≠0) :
    threshold K D≤|polynomial e (scaled (D*Y) (e x.val))| := by
  let N : ℝ := (norm K J:ℝ)*norm K (target J x).val
  have Npos : 0<N := mul_pos (by exact_mod_cast HBMTranslatedIdealCounting.positive J)
    (by exact_mod_cast HBMTranslatedIdealCounting.positive (target J x).val)
  have dpos : (0:ℝ)<Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have a : -1≤Real.log N*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y := by
    by_contra! h
    apply nz
    change max 0 (1-|Real.log N*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y|)=0
    exact max_eq_left (by linarith [(neg_le_abs (Real.log N*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y))])
  rw [←div_eq_mul_inv] at a
  have b : (Real.log Y-1)*(Module.finrank ℚ K:ℝ)≤Real.log N :=
    (le_div_iff₀ dpos).1 (by linarith)
  rw [mul_comm,←Real.exp_le_exp,Real.exp_nat_mul,Real.exp_sub,Real.exp_log yp,Real.exp_log Npos] at b
  have id : N=|(Algebra.norm ℚ (x.val.val:K):ℝ)| := by
    change (norm K J:ℝ)*norm K (target J x).val=_
    rw [norm_span x,norm_eq_norm]
    norm_cast
  rw [HBMTranslatedHeckeNormForm.evaluate,abs_div,abs_of_pos (pow_pos (mul_pos dp yp) _),←id]
  apply (le_div_iff₀ (pow_pos (mul_pos dp yp) _)).2
  apply le_trans _ b
  rw [threshold,←mul_pow,Real.exp_neg]
  apply le_of_eq;congr 1;field_simp

#print axioms separate
end ThreeCubesResearch.HBMTranslatedHeckeNormSeparation
