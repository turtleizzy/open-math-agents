import HBMTranslatedHeckeRadialDilation
import HBMTranslatedHeckeMellinDilation

/-! In its half-plane of absolute convergence, the actual ideal-class
Dirichlet series equals the normalized Mellin transform of its integral
lattice count. The normalization is explicit and nonvanishing. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMellinSeries
open NumberField Complex HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeTentMellin
  HBMTranslatedHeckeRadialDilation HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeMellinDilation Finset
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

def series (a : NZ K→ℂ) (s : ℂ) := ∑' I : ClassIdeals K J,a I.val*(norm K I.val:ℂ)^(-s)

theorem pointwise (a : NZ K→ℂ) {Y : ℝ} (yp : 0<Y) :
    HasSum (fun I : ClassIdeals K J => a I.val*kernel (scale J I.val*Y)) (count J a Y) := by
  simp_rw [translate J _ yp]
  change HasSum (weights J Y a) (∑' I,weights J Y a I)
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s:=ideals J Y)
  intro I off
  have bad : ¬norm K I.val≤cutoff (K:=K) Y := by simpa [ideals] using off
  have z : radial (J:=J) Y I.val=0 := by by_contra nz;exact bad (limited J Y _ nz)
  simp [weights,z]

theorem majorant (a : NZ K→ℂ) (unit : ∀ I,‖a I‖≤1) (s : ℂ) (hs : 1<s.re) :
    Summable (fun I : ClassIdeals K J => ‖a I.val‖*(scale J I.val)^(-(-(Module.finrank ℚ K:ℂ)*s).re)) := by
  have re : -(-(Module.finrank ℚ K:ℂ)*s).re=(Module.finrank ℚ K:ℝ)*s.re := by simp
  simp_rw [re,rpow J _ _,size,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have sm := ((summable_ideals K hs).subtype (fun I : NZ K => ClassGroup.mk0 I=(ClassGroup.mk0 J)⁻¹)).mul_left ((norm K J:ℝ)^(-s.re))
  apply sm.of_nonneg_of_le (fun I => mul_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  intro I
  exact mul_le_of_le_one_left (by positivity) (unit I.val)

theorem identity (a : NZ K→ℂ) (unit : ∀ I,‖a I‖≤1) (s : ℂ) (hs : 1<s.re) :
    mellin (count J a) (-(Module.finrank ℚ K:ℂ)*s)=
      ((norm K J:ℂ)^(-s)*factor (-(Module.finrank ℚ K:ℂ)*s))*series J a s := by
  let index (I : NZ K) : Σ n : ℕ,↥(below K n) := ⟨norm K I,I,(mem_below I).2 le_rfl⟩
  letI : Countable (NZ K) := Function.Injective.countable (f:=index) (fun a b eq => congrArg (fun z : Σ n : ℕ,↥(below K n) => z.2.val) eq)
  let z := -(Module.finrank ℚ K:ℂ)*s
  have zn : z≠0 := mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne'))
    (by intro zero;rw [zero,Complex.zero_re] at hs;linarith)
  have h := interchange kernel (count J a) z (fun I : ClassIdeals K J => a I.val) (fun I => scale J I.val)
    (fun I => scale_pos J I.val) (kernel_converges z) (fun _ yp => pointwise J a yp) (majorant J a unit s hs)
  rw [←h.tsum_eq,series,←tsum_mul_left]
  apply tsum_congr;intro I
  rw [show -z=(Module.finrank ℚ K:ℂ)*s by dsimp [z];ring,cpow J I.val s,HBMTranslatedHeckeTentMellin.exact z zn,
    size,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  simp only [Complex.ofReal_natCast];ring

#print axioms identity
end ThreeCubesResearch.HBMTranslatedHeckeMellinSeries
