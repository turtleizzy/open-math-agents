import HBMTranslatedHeckeArchCoordinates
import HBMTranslatedHeckeUnitWindow

/-! Combining the radial logarithm and the compact unit window bounds every
archimedean logarithm uniformly, including the distinguished omitted place. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLogWindowBounds
open Finset NumberField NumberField.Units NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
  HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeUnitWindow
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

def average : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (∑ w,(mult w:ℝ)*v w)*(Module.finrank ℚ K:ℝ)⁻¹
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_mul]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_assoc]
                      simp_rw [mul_comm (mult _:ℝ) a, mul_assoc, ←mul_sum]
                      ring

def components : (InfinitePlace K → ℝ) →ₗ[ℝ] (Fin (rank K) → ℝ) :=
  (((basisUnitLattice K).ofZLatticeBasis ℝ _).equivFun: _ ≃ₗ[ℝ] _).toLinearMap.comp (center K)

def chart := (components K).prod (average K)

theorem injective : Function.Injective (chart K) := by
  apply LinearMap.ker_eq_bot.1
  apply LinearMap.ker_eq_bot'.2
  intro v z
  have av : average K v=0 := congrArg Prod.snd z
  have co : components K v=0 := congrArg Prod.fst z
  have ce : center K v=0 := ((basisUnitLattice K).ofZLatticeBasis ℝ _).equivFun.injective (by
    rw [map_zero]; exact co)
  have off {w : InfinitePlace K} (h : w ≠ w₀) : v w=0 := by
    have eq := congrFun ce ⟨w,h⟩
    change (mult w:ℝ)*(v w-average K v)=0 at eq
    rw [av,sub_zero] at eq
    exact (mul_eq_zero.1 eq).resolve_left mult_coe_ne_zero
  have s : (∑ w : InfinitePlace K,(mult w:ℝ)*v w)=0 := by
    change _*(Module.finrank ℚ K:ℝ)⁻¹=0 at av
    exact (mul_eq_zero.1 av).resolve_right (inv_ne_zero (Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne'))
  ext w
  by_cases eq : w=w₀
  · subst w
    rw [Finset.sum_eq_single w₀ (fun b _ hb => by simp [off hb]) (by simp)] at s
    exact (mul_eq_zero.1 s).resolve_left mult_coe_ne_zero
  · exact off eq

theorem bounded : ∃ C : ℝ,0<C ∧ ∀ v : InfinitePlace K→ℝ,
    ‖v‖≤C*max ‖components K v‖ |average K v| := by
  obtain ⟨g,hg⟩ := (chart K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (injective K))
  let G := LinearMap.toContinuousLinearMap (𝕜:=ℝ) g
  refine ⟨‖G‖+1,by positivity,?_⟩
  intro v
  have eq : G (chart K v)=v := congrArg (fun (f : (InfinitePlace K→ℝ)→ₗ[ℝ](InfinitePlace K→ℝ)) => f v) hg
  calc
    _ = ‖G (chart K v)‖ := congrArg norm eq.symm
    _ ≤ ‖G‖*‖chart K v‖ := G.le_opNorm _
    _ ≤ (‖G‖+1)*‖chart K v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = _ := rfl

theorem window_bound {ι : Type*} [Fintype ι] (v : ι→ℝ) (nv : window v≠0) : ‖v‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  by_contra! ng
  have t : tent (v i)=0 := max_eq_left (by rw [←Real.norm_eq_abs];linarith)
  exact nv (Finset.prod_eq_zero (Finset.mem_univ i) t)

theorem places (B : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ (v : InfinitePlace K→ℝ),window (components K v)≠0 → |average K v|≤B →
      ∀ w, |v w|≤C := by
  obtain ⟨C,cp,hc⟩ := bounded K
  refine ⟨C*max 1 B,mul_pos cp (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),?_⟩
  intro v hv ha w
  calc
    |v w| = ‖v w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖v‖ := norm_le_pi_norm _ _
    _ ≤ _ := (hc v).trans (mul_le_mul_of_nonneg_left (max_le_max (window_bound _ hv) ha) cp.le)

#print axioms places
end ThreeCubesResearch.HBMTranslatedHeckeLogWindowBounds
