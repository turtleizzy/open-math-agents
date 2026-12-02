import HBMTranslatedHeckePrincipalLandau

/-! Away from a height interval of width proportional to the contour
shift, removing the pole-clearing factor changes a horizontal ratio
by at most one percent. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalPoleRatio
open NumberField Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckePrincipalOmittedContinuation HBMTranslatedHeckePrincipalLandau
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def poleSize (u y : ℝ) := ‖(u:ℂ)+I*y‖

theorem pole_control {η y : ℝ} (ep : 0<η) (high : 300*η≤|y|) :
    poleSize (4*η) y≤(101/100)*poleSize η y := by
  have imag : |y|≤poleSize η y := by simpa [poleSize] using Complex.abs_im_le_norm ((η:ℂ)+I*y)
  have diff : ((4*η:ℝ):ℂ)+I*y=((η:ℂ)+I*y)+(3*η:ℝ) := by push_cast;ring
  have bd := norm_add_le ((η:ℂ)+I*y) ((3*η:ℝ):ℂ)
  rw [←diff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at bd
  change poleSize (4*η) y≤poleSize η y+3*η at bd
  linarith

theorem remove (deg : Module.finrank ℚ K=3) (Q : NZ K) {y η C : ℝ} (ep : 0<η) (high : 300*η≤|y|) (cp : 0≤C)
    (h : size deg Q (1+η) y≤C*size deg Q (1+4*η) y) :
    HBMTranslatedHeckeLandauLift.size Q.val 1 (1+η) y≤
      (101/100)*C*HBMTranslatedHeckeLandauLift.size Q.val 1 (1+4*η) y := by
  have eq (r : ℝ) (rp : 0<r) : size deg Q (1+r) y=poleSize r y*HBMTranslatedHeckeLandauLift.size Q.val 1 (1+r) y := by
    unfold size HBMTranslatedHeckeLandauLift.size poleSize
    rw [agrees deg Q _ (by simp;linarith),norm_mul]
    congr 2;push_cast;ring
  have pos : 0<poleSize η y := by
    apply norm_pos_iff.2;intro e
    have rr:=congrArg Complex.re e;simp at rr;linarith
  rw [eq η ep,eq (4*η) (by positivity)] at h
  let B:=HBMTranslatedHeckeLandauLift.size Q.val 1 (1+4*η) y
  apply le_of_mul_le_mul_left (a:=poleSize η y)
  · apply h.trans
    change C*(poleSize (4*η) y*B)≤poleSize η y*((101/100)*C*B)
    have h1 := mul_le_mul_of_nonneg_right (pole_control ep high) (show 0≤B from norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left h1 cp).trans_eq (by ring)
  · exact pos

#print axioms pole_control
#print axioms remove
end ThreeCubesResearch.HBMTranslatedHeckePrincipalPoleRatio
