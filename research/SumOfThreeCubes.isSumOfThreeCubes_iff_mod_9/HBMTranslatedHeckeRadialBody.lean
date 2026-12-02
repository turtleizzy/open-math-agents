import HBMTranslatedHeckeMinkowskiChart
import HBMTranslatedHeckeTentCutoff

/-! A globally Lipschitz mixed-embedding weight equal to the norm annulus
times the unit window on its nonsingular points, and zero at singular points.
All its nonzero values have uniformly bounded coefficients and place norms
uniformly bounded away from zero. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRadialBody
open NumberField Finset HBMTranslatedPrimitiveTriples HBMTranslatedIdealCounting
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeLogOscillation HBMTranslatedHeckeTentCutoff
open scoped Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def logs (e : J.val ≃ₗ[ℤ]Vec) (u : Fin 3→ℝ) (w : InfinitePlace K) := Real.log ‖form e w u‖

def clipped (e : J.val ≃ₗ[ℤ]Vec) (δ : ℝ≥0) (u : Fin 3→ℝ) (w : InfinitePlace K) :=
  Real.log (max (δ:ℝ) ‖form e w u‖)

theorem clipped_lip (e : J.val ≃ₗ[ℤ]Vec) (δ : ℝ≥0) (dp : 0<δ) :
    LipschitzWith ((∑ w,size e w)/δ) (clipped e δ) := by
  apply LipschitzWith.of_dist_le_mul;intro u v
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2
  intro w
  have n : LipschitzWith (size e w) (fun x => ‖form e w x‖) := by
    rw [←one_mul (size e w)]
    exact lipschitzWith_one_norm.comp (HBMTranslatedHeckeEmbeddingChart.lipschitz e w)
  have b := (n.const_max (δ:ℝ)).dist_le_mul u v
  rw [Real.dist_eq] at b ⊢
  apply (log_gap (by exact_mod_cast dp) (le_max_left (δ:ℝ) _) (le_max_left (δ:ℝ) _)).trans
  rw [NNReal.coe_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ δ.coe_nonneg
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  exact_mod_cast Finset.single_le_sum (fun (w : InfinitePlace K) _ => (show (0 : ℝ≥0) ≤ size e w from bot_le)) (mem_univ w)

theorem body (e : J.val ≃ₗ[ℤ]Vec) :
    ∃ (F : (Fin 3→ℝ)→ℝ) (L δ : ℝ≥0) (R : ℝ),0<δ ∧ 0<R ∧ LipschitzWith L F ∧
      (∀ u,0≤F u ∧ F u≤1) ∧
      (∀ u,F u≠0 → ‖u‖≤R ∧ ∀ w,(δ:ℝ)≤‖form e w u‖) ∧
      (∀ u,(∀ w,form e w u≠0) → F u=cut K (logs e u)) := by
  obtain ⟨C,cp,h⟩ := HBMTranslatedHeckeTentCutoff.support K
  obtain ⟨B,bp,box⟩ := HBMTranslatedHeckeMinkowskiChart.reverse_bound J e
  obtain ⟨L,hL⟩ := HBMTranslatedHeckeTentCutoff.lipschitz K
  let δ : ℝ≥0 := ⟨Real.exp (-C-1),(Real.exp_pos _).le⟩
  have dp : 0<δ := Real.exp_pos _
  have ld : Real.log (δ:ℝ)= -C-1 := Real.log_exp _
  let F := fun u => cut K (clipped e δ u)
  have good (u : Fin 3→ℝ) (nz : F u≠0) (w : InfinitePlace K) : (δ:ℝ)≤‖form e w u‖ := by
    by_contra! bad
    have t := (abs_le.1 (h _ nz w)).1
    rw [clipped,max_eq_left bad.le,ld] at t
    linarith
  refine ⟨F,L*((∑ w,size e w)/δ),δ,B*Real.exp C,dp,mul_pos bp (Real.exp_pos _),
    hL.comp (clipped_lip e δ dp),fun u => bounded K _,?_,?_⟩
  · intro u nz
    refine ⟨box u (Real.exp_pos _).le (fun w => ?_),good u nz⟩
    have t := (abs_le.1 (h _ nz w)).2
    rw [clipped,max_eq_right (good u nz w)] at t
    rwa [←Real.exp_le_exp,Real.exp_log (lt_of_lt_of_le (by exact_mod_cast dp) (good u nz w))] at t
  · intro u nonzero
    by_cases all : ∀ w,(δ:ℝ)≤‖form e w u‖
    · apply congrArg (cut K);funext w;exact congrArg Real.log (max_eq_right (all w))
    obtain ⟨w,bad⟩ := not_forall.1 all
    have zf : F u=0 := by by_contra nz;exact bad (good u nz w)
    rw [zf]
    symm;by_contra nz
    have t := (abs_le.1 (h _ nz w)).1
    have z := Real.log_lt_log (norm_pos_iff.2 (nonzero w)) (lt_of_not_ge bad)
    rw [ld] at z
    change -C≤Real.log ‖form e w u‖ at t
    linarith

#print axioms body
end ThreeCubesResearch.HBMTranslatedHeckeRadialBody
