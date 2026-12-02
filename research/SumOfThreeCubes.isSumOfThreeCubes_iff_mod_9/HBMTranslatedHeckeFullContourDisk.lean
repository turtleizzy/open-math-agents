import HBMTranslatedHeckeFullLandau
import HBMTranslatedHeckeLogWidth
import HBMTranslatedHeckeLandauExpansion

/-! Uniform Jensen data and horizontal separation of every disk zero
from the inner half of the logarithmic strip. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullContourDisk
open HBMTranslatedHeckePositivity HBMTranslatedHeckeFullHarmonicContinuation NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauFactor
  HBMTranslatedHeckeLandauEstimate HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeEulerCenter
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def translated (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (y : ℝ) (w : ℂ) :=
  continued Q ν (center y+w)

theorem data (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val ν≠imprimitive (modulus (K:=K) q).val 1) (y : ℝ),
      let f:=translated (modulus (K:=K) q).val ν y
      ∃ M : ℝ,1≤M ∧ AnalyticOnNhd ℂ f outer ∧ f 0≠0 ∧ (∀ w∈outer,‖f w‖≤M) ∧
        0<M/‖f 0‖ ∧ M/‖f 0‖≤A*parameter q t y := by
  obtain ⟨B,bp,unif⟩ := HBMTranslatedHeckeFullHarmonicContinuation.polynomial deg
  have z1 : 1≤zetaCap K := le_max_left _ _
  have zp : 0<zetaCap K := zero_lt_one.trans_le z1
  refine ⟨B*zetaCap K,one_le_mul_of_one_le_of_one_le bp z1,?_⟩
  intro q inst ql χ t ν r nc y f
  let Q := (modulus (K:=K) q).val
  let P:=parameter q t y
  let M:=B*P
  have m1 : 1≤M := one_le_mul_of_one_le_of_one_le bp (parameter_pos ql t y)
  have hcenter (z : ℂ) (hz : z∈outer) : center y+z∈closedBall (center y) (1/2:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using (mem_closedBall_zero_iff.1 hz)
  have st (z : ℂ) (hz : z∈outer) := HBMTranslatedHeckeJensenCount.strip y _ (hcenter z hz)
  have hd : DifferentiableOn ℂ (continued Q ν) {w : ℂ | 2/3<w.re} := fun w hw =>
    (HBMTranslatedHeckeFullHarmonicContinuation.holomorphic deg q ql χ t ν r nc w hw).differentiableWithinAt
  have low : (zetaCap K)⁻¹≤‖f 0‖ := by
    have rc : 1<(center y).re := by norm_num [HBMTranslatedHeckeEulerCenter.center]
    have base:=lower deg Q ν y
    rw [HBMTranslatedHeckeGlobalContinuation.euler deg Q ν _ rc] at base
    change (zetaCap K)⁻¹≤‖continued Q ν (center y+0)‖
    rw [add_zero,agrees deg Q ν _ rc];exact base
  have fp : 0<‖f 0‖ := (inv_pos.2 zp).trans_le low
  refine ⟨M,m1,?_,norm_pos_iff.1 fp,?_,div_pos (zero_lt_one.trans_le m1) fp,?_⟩
  · intro z hz
    apply (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ (by
      change 2/3<(center y+z).re;linarith [(st z hz).1])).comp
    fun_prop
  · intro z hz
    obtain ⟨l,u,d⟩ := st z hz
    apply (unif q ql χ t ν r nc _ l u).trans
    calc
      _ ≤ B*q*(1+‖t‖)*(2+|y|)^2 := by gcongr
      _ = _ := by dsimp [M,P,parameter];ring
  · apply (div_le_iff₀ fp).2
    have prod : 1≤zetaCap K*‖f 0‖ := by rw [←one_div,div_le_iff₀ zp,mul_comm] at low;exact low
    calc
      M ≤ M*(zetaCap K*‖f 0‖) := le_mul_of_one_le_right (zero_le_one.trans m1) prod
      _ = _ := by dsimp [M,P];ring

#print axioms data
end ThreeCubesResearch.HBMTranslatedHeckeFullContourDisk
