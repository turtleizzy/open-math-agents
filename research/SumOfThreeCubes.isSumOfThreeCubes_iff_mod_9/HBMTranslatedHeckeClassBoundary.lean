import HBMTranslatedHeckeClassCancellation

/-! The Euler product of an ordinary class character of order greater
than two cannot have a linear zero upon approaching one from the
right, without requiring an independently assumed continuation. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassBoundary
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckePositivity HBMTranslatedHeckePhase HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePoleBound HBMTranslatedHeckeClassCancellation Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem ratio_bound {L U T : ℝ→ℝ} (nonneg : ∀ x,0≤L x ∧ 0≤U x ∧ 0≤T x)
    (pos : ∀ x,1<x → 1≤U x^3*L x^4*T x) {C : ℝ} (cp : 0<C)
    (bounded : ∀ᶠ x : ℝ in 𝓝[>] 1,(x-1)*U x≤C)
    (vanish : Tendsto (fun x : ℝ => (x-1)*T x) (𝓝[>] 1) (𝓝 0)) :
    Tendsto (fun x : ℝ => L x/(x-1)) (𝓝[>] 1) atTop := by
  apply tendsto_atTop.2;intro B
  let M := max B 1
  have mp : 0<M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have dc : 0<C^3*M^4 := by positivity
  filter_upwards [self_mem_nhdsWithin,bounded,vanish.eventually_lt_const (inv_pos.2 dc)] with x hx hb ht
  have h1 : 1<x := hx
  have u0 : 0≤(x-1)*U x := mul_nonneg (by linarith) (nonneg x).2.1
  have t0 : 0≤(x-1)*T x := mul_nonneg (by linarith) (nonneg x).2.2
  by_contra! low
  have lb : L x/(x-1)≤M := low.le.trans (le_max_left _ _)
  have ub : ((x-1)*U x)^3*(L x/(x-1))^4≤C^3*M^4 :=
    mul_le_mul (pow_le_pow_left₀ u0 hb _) (pow_le_pow_left₀ (div_nonneg (nonneg x).1 (by linarith)) lb _)
      (by positivity) (by positivity)
  have eq : ((x-1)*U x)^3*(L x/(x-1))^4*((x-1)*T x)=U x^3*L x^4*T x := by
    field_simp [sub_ne_zero.2 h1.ne']
  have h := (mul_le_mul_of_nonneg_right ub t0).trans_lt (mul_lt_mul_of_pos_left ht dc)
  rw [eq,mul_inv_cancel₀ dc.ne'] at h
  exact (pos x h1).not_gt h

theorem no_linear_zero (χ : ClassGroup (𝓞 K)→*Phase) (hχ : χ^2≠1) :
    Tendsto (fun x : ℝ => ‖classL χ x‖/(x-1)) (𝓝[>] 1) atTop := by
  let ν := χ.comp (ClassGroup.mk K)
  have ps : (χ^2).comp (ClassGroup.mk K)=ν^2 := by ext I;rfl
  let C := dedekindZeta_residue K+1
  have c0 : dedekindZeta_residue K<C := by dsimp [C];linarith
  apply ratio_bound (U:=fun x => ‖productValue (imprimitive (⊤ : Ideal (𝓞 K)) 1) x‖)
    (T:=fun x => ‖classL (χ^2) x‖) (C:=C)
  · intro x;exact ⟨norm_nonneg _,norm_nonneg _,norm_nonneg _⟩
  · intro x hx
    simpa [classL,ps,ν,norm_mul,norm_pow] using product_three (⊤ : Ideal (𝓞 K)) ν hx 0
  · exact (dedekindZeta_residue_pos K).trans c0
  · filter_upwards [residue_majorant K c0] with x h
    exact h _ (omitted_norm ⊤ 1) (x:ℂ) rfl
  · have lim := (cancellation (χ^2) hχ).norm
    rw [norm_zero] at lim
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    have h1 : 1<x := h
    rw [norm_mul,←ofReal_one,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

#print axioms no_linear_zero
end ThreeCubesResearch.HBMTranslatedHeckeClassBoundary
