import HBMTranslatedHeckeNormSeparation

/-! A Lipschitz cutoff selects precisely the positive-norm generators
contributing to the smoothed annulus. Its geometric constants depend only
on the fixed field, ideal basis and scale normalization. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeNormChamber
open NumberField NumberField.mixedEmbedding HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples
  HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeRadialNorm
  HBMTranslatedHeckeNormForm HBMTranslatedHeckeNormSeparation
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def interval (x : ℝ) := max (-1) (min 1 x)

theorem interval_lip : LipschitzWith 1 interval := (LipschitzWith.id.const_min 1).const_max (-1)

def cube (u : Fin 3→ℝ) (i : Fin 3) := interval (u i)

theorem cube_lip : LipschitzWith 1 cube := by
  apply LipschitzWith.of_dist_le_mul;intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).2;intro i
  have h : dist (interval (x i)) (interval (y i)) ≤ dist (x i) (y i) := by
    simpa only [NNReal.coe_one,one_mul] using interval_lip.dist_le_mul (x i) (y i)
  exact h.trans ((dist_pi_le_iff dist_nonneg).1 le_rfl i)

theorem inside (u : Fin 3→ℝ) : cube u∈Metric.closedBall (0:Fin 3→ℝ) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i;rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem fixed (u : Fin 3→ℝ) (h : ∀ i,-1≤u i ∧ u i≤1) : cube u=u := by
  funext i;apply (max_eq_right _).trans (min_eq_right (h i).2)
  exact le_min (by norm_num) (h i).1

def ramp (ε : ℝ) (z : ℝ) := max 0 (min 1 (z/ε))

theorem ramp_lip (ε : ℝ) : LipschitzWith ‖ε⁻¹‖₊ (ramp ε) := by
  have h : LipschitzWith ‖ε⁻¹‖₊ (fun z : ℝ => z/ε) := by
    apply LipschitzWith.of_dist_le_mul;intro x y
    rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,coe_nnnorm,Real.norm_eq_abs,abs_inv]
    ring_nf;exact le_rfl
  exact (h.const_min 1).const_max 0

def mask (e : J.val ≃ₗ[ℤ]Vec) (D : ℝ) (u : Fin 3→ℝ) :=
  ramp (threshold K D) (polynomial e (cube u))

theorem bounds (e : J.val ≃ₗ[ℤ]Vec) (D : ℝ) (u : Fin 3→ℝ) : 0≤ mask e D u ∧ mask e D u≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem mask_lip (e : J.val ≃ₗ[ℤ]Vec) (D : ℝ) : ∃ A,LipschitzWith A (mask e D) := by
  obtain ⟨L,hl⟩ := on_cube e
  have ca : LipschitzWith L (polynomial e ∘ cube) := by
    apply LipschitzWith.of_dist_le_mul;intro x y
    exact (hl.dist_le_mul _ (inside x) _ (inside y)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one,one_mul] using cube_lip.dist_le_mul x y) L.coe_nonneg)
  exact ⟨_,(ramp_lip (threshold K D)).comp ca⟩

theorem exact_on_sources (e : J.val ≃ₗ[ℤ]Vec) {Y D : ℝ} (yp : 0<Y) (dp : 0<D) (x : Nonzero J)
    (nz : radial (J:=J) Y (target J x).val≠0) (box : ∀ i,-1≤ scaled (D*Y) (e x.val) i ∧ scaled (D*Y) (e x.val) i≤1) :
    mask e D (scaled (D*Y) (e x.val))=if 0<Algebra.norm ℚ (x.val.val:K) then 1 else 0 := by
  rw [mask,fixed _ box,ramp,HBMTranslatedHeckeNormForm.evaluate]
  have h := separate e yp dp x nz
  rw [HBMTranslatedHeckeNormForm.evaluate] at h
  have ep := HBMTranslatedHeckeNormSeparation.positive (K:=K) dp
  have b : 0<(D*Y)^Module.finrank ℚ K := pow_pos (mul_pos dp yp) _
  split_ifs with s
  · have a : (0:ℝ)<(Algebra.norm ℚ (x.val.val:K):ℝ) := by exact_mod_cast s
    rw [abs_of_pos (div_pos a b)] at h
    rw [min_eq_left ((one_le_div ep).2 h),max_eq_right zero_le_one]
  · have a : ((Algebra.norm ℚ (x.val.val:K):ℚ):ℝ)≤0 := by exact_mod_cast le_of_not_gt s
    have z := div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg a b.le) ep.le
    exact max_eq_left (le_trans (min_le_right _ _) z)

#print axioms mask_lip
#print axioms exact_on_sources
end ThreeCubesResearch.HBMTranslatedHeckeNormChamber
