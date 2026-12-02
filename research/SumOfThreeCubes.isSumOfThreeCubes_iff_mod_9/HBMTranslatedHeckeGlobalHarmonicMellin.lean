import HBMTranslatedHeckeGlobalRadialDilation
import HBMTranslatedHeckeRadialDilation
import HBMTranslatedHeckeMellinDilation

/-! The Mellin identity for the common global norm window and the actual Euler product. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGlobalHarmonicMellin
open NumberField Complex HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeTentMellin
  HBMTranslatedHeckeRadialDilation HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeMellinDilation HBMTranslatedHeckeGlobalRadialDilation Finset
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def series (a : NZ K→ℂ) (s : ℂ) := ∑' I : NZ K,a I*(norm K I:ℂ)^(-s)

theorem pointwise (a : NZ K→ℂ) {Y : ℝ} (yp : 0<Y) :
    HasSum (fun I : NZ K => a I*kernel (scale (1:NZ K) I*Y)) (all a Y) := by
  simp_rw [translate (1:NZ K) _ yp]
  change HasSum (fun I : NZ K => a I*(window Y I:ℂ)) _
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s:=below K (cutoff (K:=K) Y));intro I off
  have bad : ¬norm K I≤cutoff (K:=K) Y := by intro h;exact off ((mem_below I).2 h)
  have z : window Y I=0 := by by_contra nz;exact bad (limited (1:NZ K) Y I nz)
  simp [z]

theorem majorant (a : NZ K→ℂ) (unit : ∀ I,‖a I‖≤1) (s : ℂ) (hs : 1<s.re) :
    Summable (fun I : NZ K => ‖a I‖*(scale (1:NZ K) I)^(-(-(Module.finrank ℚ K:ℂ)*s).re)) := by
  have re : -(-(Module.finrank ℚ K:ℂ)*s).re=(Module.finrank ℚ K:ℝ)*s.re := by simp
  simp_rw [re,rpow (1:NZ K) _ _,size,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have sm := (summable_ideals K hs).mul_left ((norm K (1:NZ K):ℝ)^(-s.re))
  apply sm.of_nonneg_of_le (fun I => mul_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  intro I
  exact mul_le_of_le_one_left (by positivity) (unit I)

theorem identity (a : NZ K→ℂ) (unit : ∀ I,‖a I‖≤1) (s : ℂ) (hs : 1<s.re) :
    mellin (all a) (-(Module.finrank ℚ K:ℂ)*s)=
      ((norm K (1:NZ K):ℂ)^(-s)*factor (-(Module.finrank ℚ K:ℂ)*s))*series a s := by
  let index (I : NZ K) : Σ n : ℕ,↥(below K n) := ⟨norm K I,I,(mem_below I).2 le_rfl⟩
  letI : Countable (NZ K) := Function.Injective.countable (f:=index) (fun a b eq => congrArg (fun z : Σ n : ℕ,↥(below K n) => z.2.val) eq)
  let z := -(Module.finrank ℚ K:ℂ)*s
  have zn : z≠0 := mul_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne'))
    (by intro zero;rw [zero,Complex.zero_re] at hs;linarith)
  have h := interchange kernel (all a) z (fun I : NZ K => a I) (fun I => scale (1:NZ K) I)
    (fun I => scale_pos (1:NZ K) I) (kernel_converges z) (fun _ yp => pointwise a yp) (majorant a unit s hs)
  rw [←h.tsum_eq,series,←tsum_mul_left]
  apply tsum_congr;intro I
  rw [show -z=(Module.finrank ℚ K:ℂ)*s by dsimp [z];ring,cpow (1:NZ K) I s,HBMTranslatedHeckeTentMellin.exact z zn,
    size,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  simp only [Complex.ofReal_natCast];ring

theorem euler (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*HBMTranslatedHeckeUnitTwist.Phase) (s : ℂ) (sp : 1<s.re) :
    mellin (all (HBMTranslatedHeckeWeight.amplitude Q ν)) (-3*s)/factor (-3*s)=
      HBMTranslatedHeckePositivity.productValue (HBMTranslatedHeckePositivity.imprimitive Q ν) s := by
  have eq:=identity (HBMTranslatedHeckeWeight.amplitude Q ν) (HBMTranslatedHeckeClassContinuation.unit Q ν) s sp
  have one : norm K (1:NZ K)=1 := Ideal.absNorm.map_one
  rw [deg,one] at eq;push_cast at eq;rw [Complex.one_cpow,one_mul] at eq
  rw [eq,mul_div_cancel_left₀ _ (HBMTranslatedHeckeTentMellin.nonzero (by simp;linarith)),HBMTranslatedHeckeWeight.genuine Q ν sp]
  rfl

#print axioms euler
#print axioms identity
end ThreeCubesResearch.HBMTranslatedHeckeGlobalHarmonicMellin
