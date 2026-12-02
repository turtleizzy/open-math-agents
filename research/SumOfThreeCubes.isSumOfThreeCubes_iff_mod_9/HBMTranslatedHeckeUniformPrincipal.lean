import HBMTranslatedHeckeModulusLoss

/-! Abelian prime-ideal mass with a polynomially growing conductor in
the reciprocal distance to one, uniformly for all such moduli. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeUniformPrincipal
open NumberField Finset HBMTranslatedIdealCounting HBMTranslatedHeckeMertens
  HBMTranslatedHeckeDegreeOneMertens HBMTranslatedHeckeModulusLoss Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def sigma (H : ℝ) : ℝ := 1+Real.exp (-H)

theorem sigma_limit : Tendsto sigma atTop (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_,Eventually.of_forall (fun H => show 1<1+Real.exp (-H) by linarith [Real.exp_pos (-H)])⟩
  change Tendsto (fun H : ℝ => 1+Real.exp (-H)) atTop (𝓝 1)
  simpa using ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add Real.tendsto_exp_neg_atTop_nhds_zero)

theorem uniform {A : ℝ} (ha : 0≤A) (Q : ℝ→NZ K)
    (moduli : ∀ᶠ H in atTop,(norm K (Q H):ℝ)≤Real.exp (A*H)) :
    Tendsto (fun H => visible (Q H) (sigma H)/H) atTop (𝓝 1) := by
  let total (H : ℝ) := ∑' P : First K,power (sigma H) P.val
  have xp (H : ℝ) : 1<sigma H := by unfold sigma;linarith [Real.exp_pos (-H)]
  have asym : Tendsto (fun H : ℝ => total H-H) atTop (𝓝 (constant K)) := by
    apply ((HBMTranslatedHeckeDegreeOneMertens.asymptotic K).comp sigma_limit).congr
    intro H;dsimp only [Function.comp_apply,total];rw [sigma,add_sub_cancel_left,Real.log_exp];ring
  have lin : Tendsto (fun H : ℝ => total H/H) atTop (𝓝 1) := by
    have lim := (asym.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).add_const 1
    rw [mul_zero,zero_add] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H hp
    field_simp;ring
  obtain ⟨B,_,bd⟩ := root_loss K ha
  have holes : Tendsto (fun H => (total H-visible (Q H) (sigma H))/H) atTop (𝓝 0) := by
    have lim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_sqrt_atTop).const_mul B
    rw [mul_zero] at lim
    apply squeeze_zero' (g:=fun H : ℝ => B*(Real.sqrt H)⁻¹) _ _ lim
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with H hp
      exact div_nonneg (missing (Q H) (xp H)).1 hp.le
    · filter_upwards [eventually_ge_atTop (1:ℝ),moduli] with H hH hQ
      have up := (missing (Q H) (xp H)).2.trans (bd (Q H) H (sigma H) hH (xp H).le hQ)
      calc
        _ ≤ (B*Real.sqrt H)/H := div_le_div_of_nonneg_right up (by linarith)
        _ = _ := by rw [mul_div_assoc,Real.sqrt_div_self]
  have r := lin.sub holes
  rw [sub_zero] at r
  apply r.congr
  intro H;rw [sub_div];ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeUniformPrincipal
