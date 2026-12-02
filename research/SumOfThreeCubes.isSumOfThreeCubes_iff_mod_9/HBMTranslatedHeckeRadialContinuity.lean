import HBMTranslatedHeckeRadialUnfold
import Mathlib.Analysis.MellinTransform

/-! The smoothed ideal series is continuous on positive scales and
vanishes identically on the entire initial interval (0,exp(-1)]. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRadialContinuity
open NumberField HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeUnitWindow
  HBMTranslatedHeckeTentCutoff Set Finset Filter
open scoped nonZeroDivisors Classical Topology
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

def count (a : NZ K→ℂ) (Y : ℝ) := ∑' I : ClassIdeals K J,weights J Y a I

theorem local_sum (a : NZ K→ℂ) {Y Z : ℝ} (yp : 0<Y) (yz : Y≤Z) :
    count J a Y=∑ I∈ideals J Z,weights J Y a I := by
  have cut : cutoff (K:=K) Y≤cutoff (K:=K) Z := by
    apply Nat.ceil_mono;apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log yp yz]) (Nat.cast_nonneg _)
  apply tsum_eq_sum
  intro I off
  have bad : ¬norm K I.val≤cutoff (K:=K) Z := by simpa [ideals] using off
  have z : radial (J:=J) Y I.val=0 := by by_contra nz;exact bad ((limited J Y _ nz).trans cut)
  simp [weights,z]

theorem continuous (a : NZ K→ℂ) : ContinuousOn (count J a) (Ioi 0) := by
  intro y yp
  have yp : 0<y := yp
  apply ContinuousAt.continuousWithinAt
  let S := ideals J (y+1)
  have h (I : ClassIdeals K J) : ContinuousAt (fun z => weights J z a I) y := by
    unfold weights radial
    exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (tent_lip.continuous.continuousAt.comp (continuousAt_const.sub (Real.continuousAt_log yp.ne'))))
  have cs : ContinuousAt (fun z => ∑ I∈S,weights J z a I) y := by fun_prop (disch := exact h _)
  apply cs.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds yp,gt_mem_nhds (show y<y+1 by linarith)] with z zp zl
  exact local_sum J a zp zl.le

theorem at_zero (a : NZ K→ℂ) {Y : ℝ} (yp : 0<Y) (ys : Y≤Real.exp (-1)) :
    count J a Y=0 := by
  apply (tsum_congr (g:=fun _ : ClassIdeals K J => (0:ℂ)) ?_).trans tsum_zero
  intro I
  have j : (1:ℝ)≤norm K J := by exact_mod_cast positive J
  have i : (1:ℝ)≤norm K I.val := by exact_mod_cast positive I.val
  have l := Real.log_nonneg (one_le_mul_of_one_le_of_one_le j i)
  have r := Real.log_le_log yp ys
  rw [Real.log_exp] at r
  have eq : radial (J:=J) Y I.val=0 := by
    change max 0 (1-|_|)=0
    apply max_eq_left
    have nn := mul_nonneg l (inv_nonneg.2 (Nat.cast_nonneg (Module.finrank ℚ K)))
    linarith [le_abs_self (Real.log ((norm K J:ℝ)*norm K I.val)*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y)]
  simp [weights,eq]

#print axioms continuous
#print axioms at_zero
end ThreeCubesResearch.HBMTranslatedHeckeRadialContinuity
